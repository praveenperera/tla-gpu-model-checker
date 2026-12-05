//! Bounded write-time auto-eviction across all managed cache areas
//!
//! Eviction runs only on cache writes (misses), never on warm hits. Under an exclusive lock on
//! `evict.lock`, it first removes stale version directories (older `runtime/`, `bundled/`,
//! `targets/`, legacy `target/`, other-build `code/*.wscode`) and abandoned partial files, then
//! removes the least recently used managed entries across all areas until total managed size is
//! at or below the configured cap. Downloaded `nvrtc/`, locks, `tmp/`, `spill/`, foreign files,
//! active locks, the active runtime/bundled version, and protected (just-written or in-use)
//! entries are never evicted

use std::collections::{BTreeMap, BTreeSet};
use std::fs::File;
use std::io::ErrorKind;
use std::path::{Path, PathBuf};
use std::time::SystemTime;

use crate::cache::{
    self, ActiveVersions, Area, BUILD_LOCK, EVICT_LOCK, FileKind, LEGACY_TARGET, MODELS, Retention,
};

/// What one eviction pass removed
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Evicted {
    /// Stale-version directories and abandoned partial files removed
    pub stale: u64,
    /// Managed entries removed least recently used first to fit the cap
    pub lru: u64,
    pub freed_bytes: u64,
}

/// Apparent size, file count and newest file modification time of a cache entry
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct EntryMetrics {
    pub bytes: u64,
    pub files: u64,
    pub modified: Option<SystemTime>,
}

/// Measures `path` without following symlinks, saturating byte and file counts
pub fn measure_entry(path: &Path) -> EntryMetrics {
    let mut metrics = EntryMetrics::default();
    walk(path, &mut metrics);
    // an entry with no files has only its directory's modification time
    if metrics.modified.is_none() {
        metrics.modified = std::fs::symlink_metadata(path)
            .and_then(|m| m.modified())
            .ok();
    }
    metrics
}

fn walk(path: &Path, metrics: &mut EntryMetrics) {
    let Ok(meta) = std::fs::symlink_metadata(path) else {
        return;
    };
    if meta.is_dir() {
        if let Ok(rd) = std::fs::read_dir(path) {
            for child in rd.flatten() {
                walk(&child.path(), metrics);
            }
        }
        return;
    }
    metrics.files = metrics.files.saturating_add(1);
    metrics.bytes = metrics.bytes.saturating_add(meta.len());
    if let Ok(m) = meta.modified() {
        metrics.modified = Some(metrics.modified.map_or(m, |old| old.max(m)));
    }
}

/// Acquires the cache's exclusive eviction lock (`evict.lock`)
pub fn lock_evict(root: &Path) -> std::io::Result<File> {
    std::fs::create_dir_all(root)?;
    let file = File::options()
        .create(true)
        .truncate(false)
        .write(true)
        .open(root.join(EVICT_LOCK))?;
    file.lock()?;
    Ok(file)
}

/// Acquires `evict.lock` and runs bounded eviction on `root`
pub fn evict_cache(
    root: &Path,
    limit: cache::CacheLimit,
    protected: &BTreeSet<PathBuf>,
) -> Evicted {
    let cache::CacheLimit::Bytes(cap) = limit else {
        return Evicted::default();
    };
    let Ok(_lock) = lock_evict(root) else {
        return Evicted::default();
    };
    evict_locked(root, cap, protected, &ActiveVersions::current(), false)
}

/// Runs bounded eviction assuming `evict.lock` is already held by the caller
pub fn evict_locked(
    root: &Path,
    cap: u64,
    protected: &BTreeSet<PathBuf>,
    versions: &ActiveVersions,
    code_lock_held: bool,
) -> Evicted {
    evict_at(
        root,
        cap,
        protected,
        versions,
        SystemTime::now(),
        code_lock_held,
    )
}

#[derive(Debug)]
struct Candidate {
    top: &'static str,
    area: Area,
    name: String,
    path: PathBuf,
    bytes: u64,
    modified: Option<SystemTime>,
}

/// Core eviction pass with injectable `now` and `versions` for deterministic testing
pub(crate) fn evict_at(
    root: &Path,
    cap: u64,
    protected: &BTreeSet<PathBuf>,
    versions: &ActiveVersions,
    now: SystemTime,
    code_lock_held: bool,
) -> Evicted {
    let mut out = Evicted::default();
    let mut stale = Vec::new();
    let mut lru = Vec::new();
    let mut total_managed: u64 = 0;

    let mut protected_roots: BTreeSet<PathBuf> = BTreeSet::new();
    for p in protected {
        if let Some(entry_root) = cache::entry_root(root, p) {
            protected_roots.insert(entry_root);
        } else {
            protected_roots.insert(p.clone());
        }
    }

    for &top in cache::MANAGED_TOP_DIRS {
        let dir = root.join(top);
        let Ok(dir_meta) = std::fs::symlink_metadata(&dir) else {
            continue;
        };
        // never follow a symlink standing in for a cache area directory
        if !dir_meta.is_dir() {
            continue;
        }
        let Ok(entries) = std::fs::read_dir(&dir) else {
            continue;
        };
        for child in entries.flatten() {
            let Ok(ft) = child.file_type() else {
                continue;
            };
            let kind = FileKind::of(ft);
            let name = child.file_name().to_string_lossy().into_owned();
            let path = child.path();
            let modified_hint = std::fs::symlink_metadata(&path)
                .and_then(|m| m.modified())
                .ok();
            let (area, retention) =
                cache::classify_child(top, &dir, &name, kind, modified_hint, now, versions);
            match retention {
                Retention::NeverEvict => continue,
                Retention::ActiveVersion => {
                    let metrics = measure_entry(&path);
                    total_managed = total_managed.saturating_add(metrics.bytes);
                }
                Retention::StaleVersion => {
                    let metrics = measure_entry(&path);
                    if protected_roots.contains(&path) {
                        total_managed = total_managed.saturating_add(metrics.bytes);
                    } else {
                        stale.push(Candidate {
                            top,
                            area,
                            name,
                            path,
                            bytes: metrics.bytes,
                            modified: metrics.modified,
                        });
                    }
                }
                Retention::Lru => {
                    let metrics = measure_entry(&path);
                    total_managed = total_managed.saturating_add(metrics.bytes);
                    if !protected_roots.contains(&path) {
                        lru.push(Candidate {
                            top,
                            area,
                            name,
                            path,
                            bytes: metrics.bytes,
                            modified: metrics.modified,
                        });
                    }
                }
            }
        }
    }

    let mut locks = AreaLocks::new(root.to_path_buf(), code_lock_held);

    // phase 1: remove stale version directories and abandoned partial files first
    let mut removed_legacy = false;
    for c in stale {
        if locks.can_evict(&c) && remove_entry_safe(&c.path) == Removal::Gone {
            out.stale = out.stale.saturating_add(1);
            out.freed_bytes = out.freed_bytes.saturating_add(c.bytes);
            if c.top == LEGACY_TARGET {
                removed_legacy = true;
            }
        } else {
            // a stale entry that could not be removed still occupies cache space
            total_managed = total_managed.saturating_add(c.bytes);
        }
    }
    if removed_legacy {
        let _ = std::fs::remove_dir(root.join(LEGACY_TARGET));
    }

    // phase 2: remove least recently used managed entries until total <= cap
    if total_managed > cap {
        lru.sort_by(|a, b| {
            a.modified
                .cmp(&b.modified)
                .then_with(|| a.path.cmp(&b.path))
        });
        for c in lru {
            if total_managed <= cap {
                break;
            }
            if locks.can_evict(&c) && remove_entry_safe(&c.path) == Removal::Gone {
                total_managed = total_managed.saturating_sub(c.bytes);
                out.lru = out.lru.saturating_add(1);
                out.freed_bytes = out.freed_bytes.saturating_add(c.bytes);
            }
        }
    }

    out
}

/// Non-blocking area and per-entry lock guards so concurrent processes never lose in-use files
struct AreaLocks {
    root: PathBuf,
    code_lock_held: bool,
    build: Option<Option<File>>,
    code: Option<Option<File>>,
    runtimes: BTreeMap<String, Option<File>>,
}

impl AreaLocks {
    fn new(root: PathBuf, code_lock_held: bool) -> Self {
        Self {
            root,
            code_lock_held,
            build: None,
            code: None,
            runtimes: BTreeMap::new(),
        }
    }

    fn can_evict(&mut self, c: &Candidate) -> bool {
        match c.area {
            Area::Build => self.try_build_shared(),
            Area::Runtime => self.try_runtime_shared(&c.name),
            Area::Code => self.try_code_shared(),
            Area::Models if c.top == MODELS => can_evict_model(&c.path),
            Area::Models | Area::Kernels | Area::Digests => true,
            Area::Nvrtc | Area::Scratch | Area::Locks | Area::Other => false,
        }
    }

    /// Holds `build.lock` shared (non-blocking) while removing build directories so no
    /// concurrent rustc/oxide build can be writing into `targets/` or `target-oxide/`
    fn try_build_shared(&mut self) -> bool {
        let slot = self.build.get_or_insert_with(|| {
            let path = self.root.join(BUILD_LOCK);
            if let Ok(meta) = std::fs::symlink_metadata(&path)
                && !meta.is_file()
            {
                return None;
            }
            let file = File::options()
                .create(true)
                .truncate(false)
                .write(true)
                .open(path)
                .ok()?;
            match file.try_lock_shared() {
                Ok(()) => Some(file),
                Err(_) => None,
            }
        });
        slot.is_some()
    }

    /// Checks `runtime-<hash>.lock` if it already exists, without creating orphan lock files
    fn try_runtime_shared(&mut self, hash: &str) -> bool {
        let path = self.root.join(cache::runtime_lock_name(hash));
        let Ok(meta) = std::fs::symlink_metadata(&path) else {
            return true;
        };
        if !meta.is_file() {
            return false;
        }
        let slot = self.runtimes.entry(hash.to_string()).or_insert_with(|| {
            let file = File::open(&path).ok()?;
            match file.try_lock_shared() {
                Ok(()) => Some(file),
                Err(_) => None,
            }
        });
        slot.is_some()
    }

    /// Checks `code/write.lock` if not already held by this caller and if the lock file exists
    fn try_code_shared(&mut self) -> bool {
        if self.code_lock_held {
            return true;
        }
        let path = self
            .root
            .join(cache::CODE)
            .join(crate::zero_rustc::code_cache::LOCK);
        let Ok(meta) = std::fs::symlink_metadata(&path) else {
            return true;
        };
        if !meta.is_file() {
            return false;
        }
        let slot = self.code.get_or_insert_with(|| {
            let file = File::open(&path).ok()?;
            match file.try_lock_shared() {
                Ok(()) => Some(file),
                Err(_) => None,
            }
        });
        slot.is_some()
    }
}

/// Whether `model_dir` has no active shared lock on its `model.rs`
fn can_evict_model(model_dir: &Path) -> bool {
    let model_rs = model_dir.join("model.rs");
    match std::fs::symlink_metadata(&model_rs) {
        Ok(meta) if meta.is_file() => {
            let file = File::options()
                .read(true)
                .write(true)
                .open(&model_rs)
                .or_else(|_| File::open(&model_rs));
            match file {
                Ok(f) => f.try_lock().is_ok(),
                Err(e) if e.kind() == ErrorKind::NotFound => true,
                Err(_) => false,
            }
        }
        Err(e) if e.kind() == ErrorKind::NotFound => true,
        _ => false,
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Removal {
    Gone,
    Kept,
}

/// Removes a regular file or real directory without following symlinks, treating `NotFound` as
/// already removed so concurrent processes never fail each other
fn remove_entry_safe(path: &Path) -> Removal {
    let meta = match std::fs::symlink_metadata(path) {
        Ok(m) => m,
        Err(e) if e.kind() == ErrorKind::NotFound => return Removal::Gone,
        Err(_) => return Removal::Kept,
    };
    if meta.is_symlink() {
        return Removal::Kept;
    }
    let res = if meta.is_dir() {
        std::fs::remove_dir_all(path)
    } else if meta.is_file() {
        std::fs::remove_file(path)
    } else {
        return Removal::Kept;
    };
    match res {
        Ok(()) => Removal::Gone,
        Err(e) if e.kind() == ErrorKind::NotFound => Removal::Gone,
        Err(_) => Removal::Kept,
    }
}
