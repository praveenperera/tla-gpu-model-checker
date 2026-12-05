//! Bounded write-time auto-eviction across all managed cache areas
//!
//! Eviction runs only on cache writes (misses), never on warm hits. Under an exclusive lock on
//! `evict.lock`, it first removes stale version directories (older `runtime/`, `bundled/`,
//! `targets/`, legacy `target/`, other-build `code/*.wscode`) and abandoned partial files, then
//! removes the least recently used managed entries across all areas until total managed size is
//! at or below the configured cap. Downloaded `nvrtc/`, locks, `tmp/`, `spill/`, foreign files,
//! active locks, the active runtime/bundled version, and protected (just-written or in-use)
//! entries are never evicted. Each removal holds, through the whole removal, the lock its
//! writers and users hold: `build.lock` for build directories, `runtime-<hash>.lock` (and
//! `build.lock`) for runtime trees, `code/write.lock` for compiled code, and a model's own
//! `models/<key>.lock` ([`model_lock`]) for its directory

use std::collections::{BTreeMap, BTreeSet};
use std::fs::File;
use std::io::ErrorKind;
use std::path::{Path, PathBuf};
use std::time::SystemTime;

use crate::cache::{
    self, ActiveVersions, Area, BUILD_LOCK, EVICT_LOCK, FileKind, LEGACY_TARGET, MODELS, Retention,
    model_lock,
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

/// One child of a managed area's top-level directory, which counts toward the unified cap
/// whatever its [`Retention`]
#[derive(Clone, Debug)]
pub struct ManagedEntry {
    pub top: &'static str,
    pub area: Area,
    pub retention: Retention,
    pub name: String,
    pub path: PathBuf,
    pub metrics: EntryMetrics,
}

/// Every entry of a managed area under `root`: the one definition of managed bytes that
/// `cache status`, write-time eviction and `cache prune` all hold to the cap. Active
/// `runtime/`/`bundled/` trees, live partial files and protected entries count here even
/// though nothing removes them; symlinked area directories, locks and foreign files do not
pub fn managed_entries(
    root: &Path,
    now: SystemTime,
    versions: &ActiveVersions,
) -> Vec<ManagedEntry> {
    let mut out = Vec::new();
    for &top in cache::MANAGED_TOP_DIRS {
        let dir = root.join(top);
        let Ok(dir_meta) = std::fs::symlink_metadata(&dir) else {
            continue;
        };
        // never follow a symlink standing in for a cache area directory
        if !dir_meta.is_dir() {
            continue;
        }
        // a legacy shared cargo `target/` is classified and removed as one atomic unit so its
        // marker is never dropped while its build artifacts remain
        if top == LEGACY_TARGET {
            if cache::is_legacy_target(root, &dir) {
                let metrics = measure_entry(&dir);
                out.push(ManagedEntry {
                    top,
                    area: Area::Build,
                    retention: Retention::StaleVersion,
                    name: top.to_string(),
                    path: dir,
                    metrics,
                });
            }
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
                cache::classify_child(top, &name, kind, modified_hint, now, versions);
            if !area.is_managed() {
                continue;
            }
            let metrics = measure_entry(&path);
            out.push(ManagedEntry {
                top,
                area,
                retention,
                name,
                path,
                metrics,
            });
        }
    }
    out
}

/// Total bytes of `entries`, saturating
pub fn total_bytes(entries: &[ManagedEntry]) -> u64 {
    entries
        .iter()
        .fold(0u64, |acc, e| acc.saturating_add(e.metrics.bytes))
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

    let mut protected_roots: BTreeSet<PathBuf> = BTreeSet::new();
    for p in protected {
        if let Some(entry_root) = cache::entry_root(root, p) {
            protected_roots.insert(entry_root);
        } else {
            protected_roots.insert(p.clone());
        }
    }

    let entries = managed_entries(root, now, versions);
    let mut total_managed = total_bytes(&entries);
    let removable = |e: &ManagedEntry| !protected_roots.contains(&e.path);
    let (mut stale, mut lru): (Vec<ManagedEntry>, Vec<ManagedEntry>) = (Vec::new(), Vec::new());
    for e in entries {
        match e.retention {
            Retention::StaleVersion if removable(&e) => stale.push(e),
            Retention::Lru if removable(&e) => lru.push(e),
            _ => {}
        }
    }

    let mut locks = AreaLocks::new(root.to_path_buf(), code_lock_held);

    // phase 1: remove stale version directories and abandoned partial files first
    for c in stale {
        if locks.remove(&c) == Removal::Gone {
            total_managed = total_managed.saturating_sub(c.metrics.bytes);
            out.stale = out.stale.saturating_add(1);
            out.freed_bytes = out.freed_bytes.saturating_add(c.metrics.bytes);
        }
    }

    // phase 2: remove least recently used managed entries until total <= cap
    if total_managed > cap {
        lru.sort_by(|a, b| {
            a.metrics
                .modified
                .cmp(&b.metrics.modified)
                .then_with(|| a.path.cmp(&b.path))
        });
        for c in lru {
            if total_managed <= cap {
                break;
            }
            if locks.remove(&c) == Removal::Gone {
                total_managed = total_managed.saturating_sub(c.metrics.bytes);
                out.lru = out.lru.saturating_add(1);
                out.freed_bytes = out.freed_bytes.saturating_add(c.metrics.bytes);
            }
        }
    }

    // lock files of models removed by `cache clean`, `prune` or a crashed writer
    model_lock::sweep_orphans(root);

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

    /// Removes `c` while holding whatever lock keeps its users out, through the whole removal
    fn remove(&mut self, c: &ManagedEntry) -> Removal {
        match c.area {
            // a model is guarded by its own lock, held exclusively from the check through the
            // removal and unlinked only once the directory is gone
            Area::Models if c.top == MODELS => {
                let Some(lock) = model_lock::Exclusive::try_acquire(&c.path) else {
                    return Removal::Kept;
                };
                let removal = remove_entry_safe(&c.path);
                if removal == Removal::Gone {
                    lock.release_removed();
                }
                removal
            }
            _ if self.area_held(c) => remove_entry_safe(&c.path),
            _ => Removal::Kept,
        }
    }

    /// Takes (and keeps for the rest of the pass) the area lock that writers and users of `c` hold
    fn area_held(&mut self, c: &ManagedEntry) -> bool {
        match c.area {
            Area::Build => self.try_build_shared(),
            // a running check of runtime `hash` holds `runtime-<hash>.lock` shared for the
            // lifetime of its bundled modules and host tree, so eviction needs it exclusively;
            // a rustc build from an older binary reads host sources under `build.lock`
            Area::Runtime => self.try_build_shared() && self.try_runtime_exclusive(&c.name),
            Area::Code => self.try_code_shared(),
            Area::Models | Area::Kernels | Area::Digests => true,
            Area::Nvrtc | Area::Scratch | Area::Locks | Area::Other => false,
        }
    }

    /// Holds `build.lock` shared (non-blocking) while removing build directories so no
    /// concurrent rustc/oxide build can be writing into `targets/` or `target-oxide/`
    fn try_build_shared(&mut self) -> bool {
        let path = self.root.join(BUILD_LOCK);
        let slot = self.build.get_or_insert_with(|| try_shared(&path));
        slot.is_some()
    }

    /// Takes `runtime-<hash>.lock` exclusively without waiting, creating it if missing: every
    /// consumer of `bundled/<hash>/` or `runtime/<hash>/` holds it shared, so eviction never
    /// removes a runtime tree while a concurrent check of that version is reading it
    fn try_runtime_exclusive(&mut self, hash: &str) -> bool {
        let path = self.root.join(cache::runtime_lock_name(hash));
        let slot = self
            .runtimes
            .entry(hash.to_string())
            .or_insert_with(|| try_exclusive(&path));
        slot.is_some()
    }

    /// Takes `code/write.lock` shared unless this caller already holds it, creating it if
    /// missing for the same reason as [`Self::try_runtime_exclusive`]
    fn try_code_shared(&mut self) -> bool {
        if self.code_lock_held {
            return true;
        }
        let path = self
            .root
            .join(cache::CODE)
            .join(crate::zero_rustc::code_cache::LOCK);
        let slot = self.code.get_or_insert_with(|| try_shared(&path));
        slot.is_some()
    }
}

/// Opens (creating) the lock file at `path` and takes it shared without waiting; None when it is
/// held exclusively or is not a regular file
fn try_shared(path: &Path) -> Option<File> {
    if let Ok(meta) = std::fs::symlink_metadata(path)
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
    file.try_lock_shared().ok()?;
    Some(file)
}

/// Opens (creating) the lock file at `path` and takes it exclusively without waiting; None when
/// any reader or writer holds it, or when `path` is not a regular file
fn try_exclusive(path: &Path) -> Option<File> {
    if let Ok(meta) = std::fs::symlink_metadata(path)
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
    file.try_lock().ok()?;
    Some(file)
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
