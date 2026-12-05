//! Trimming the managed cache areas to the cap
//!
//! A session that wrote to the cache trims it when it ends, holding `cache.lock` exclusively
//! ([`crate::cache::Cache`]), so no process of any version is using any entry: it first removes
//! stale version directories (older `runtime/`, `bundled/`, `targets/`, legacy `target/`,
//! other-build `code/*.wscode`) and abandoned partial files, then the least recently used
//! managed entries across all areas until total managed size is at or below the cap. Downloaded
//! `nvrtc/`, locks, `tmp/`, `spill/`, foreign files, live partial files, the active
//! runtime/bundled version, and the entries the session used are never evicted

use std::collections::BTreeSet;
use std::io::ErrorKind;
use std::path::{Path, PathBuf};
use std::time::SystemTime;

use crate::cache::{self, ActiveVersions, Area, FileKind, LEGACY_TARGET, Retention};

/// What one trim removed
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

/// Trims the cache at `root` to `cap` bytes, keeping the entries under `protected`. The caller
/// holds `cache.lock` exclusively, which no process using the cache can share
pub fn trim(root: &Path, cap: u64, protected: &BTreeSet<PathBuf>) -> Evicted {
    trim_at(
        root,
        cap,
        protected,
        &ActiveVersions::current(),
        SystemTime::now(),
    )
}

/// One child of a managed area's top-level directory, which counts toward the unified cap
/// whatever its [`Retention`]
#[derive(Clone, Debug)]
pub struct ManagedEntry {
    pub top: &'static str,
    pub area: Area,
    pub retention: Retention,
    /// True when this entry belongs to another `warpspec` version and was modified within
    /// `PARTIAL_AGE`, indicating an older version without `cache.lock` may be active
    pub other_version_recent: bool,
    pub path: PathBuf,
    pub metrics: EntryMetrics,
}

/// Every entry of a managed area under `root`: the one definition of managed bytes that
/// `cache status`, trimming and `cache prune` all hold to the cap. Active `runtime/`/`bundled/`
/// trees, live partial files and protected entries count here even though nothing removes
/// them; symlinked area directories, locks and foreign files do not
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
                let info = cache::classify_retention(
                    top,
                    LEGACY_TARGET,
                    &dir,
                    metrics.modified,
                    now,
                    versions,
                );
                out.push(ManagedEntry {
                    top,
                    area: Area::Build,
                    retention: info.retention,
                    other_version_recent: info.other_version_recent,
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
            let area = cache::child_area(top, &name, kind, &path);
            if !area.is_managed() {
                continue;
            }
            let metrics = measure_entry(&path);
            let info =
                cache::classify_retention(top, &name, &path, metrics.modified, now, versions);
            out.push(ManagedEntry {
                top,
                area,
                retention: info.retention,
                other_version_recent: info.other_version_recent,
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

/// Core trim with injectable `now` and `versions` for deterministic testing
pub(crate) fn trim_at(
    root: &Path,
    cap: u64,
    protected: &BTreeSet<PathBuf>,
    versions: &ActiveVersions,
    now: SystemTime,
) -> Evicted {
    let mut out = Evicted::default();

    let protected_roots: BTreeSet<PathBuf> = protected
        .iter()
        .map(|p| cache::entry_root(root, p).unwrap_or_else(|| p.clone()))
        .collect();

    let entries = managed_entries(root, now, versions);
    let mut total_managed = total_bytes(&entries);
    // an older warpspec release (which does not hold `cache.lock`) leaves recent entries of its
    // own version or an active scratch directory in `tmp/`; when either is present, keep every
    // recently modified managed entry too so a tight cap cannot delete its live model directory
    let concurrent_legacy =
        entries.iter().any(|e| e.other_version_recent) || has_recent_scratch(root, now);
    let removable = |e: &ManagedEntry| !protected_roots.contains(&e.path);
    let (mut stale, mut lru): (Vec<ManagedEntry>, Vec<ManagedEntry>) = (Vec::new(), Vec::new());
    for e in entries {
        match e.retention {
            Retention::StaleVersion if removable(&e) => stale.push(e),
            Retention::Lru
                if removable(&e)
                    && (!concurrent_legacy || is_past_grace(e.metrics.modified, now)) =>
            {
                lru.push(e);
            }
            _ => {}
        }
    }

    // phase 1: remove stale version directories and abandoned partial files first
    for c in stale {
        if remove_entry_safe(&c.path) == Removal::Gone {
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
            if remove_entry_safe(&c.path) == Removal::Gone {
                total_managed = total_managed.saturating_sub(c.metrics.bytes);
                out.lru = out.lru.saturating_add(1);
                out.freed_bytes = out.freed_bytes.saturating_add(c.metrics.bytes);
            }
        }
    }
    out
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Removal {
    Gone,
    Kept,
}

fn is_past_grace(modified: Option<SystemTime>, now: SystemTime) -> bool {
    modified.is_some_and(|t| {
        now.duration_since(t)
            .is_ok_and(|age| age > cache::PARTIAL_AGE)
    })
}

/// Whether `tmp/` holds a warpspec scratch directory modified within `PARTIAL_AGE` (a live check
/// from an older version without `cache.lock` keeps its generator/runtime scratch dir here)
fn has_recent_scratch(root: &Path, now: SystemTime) -> bool {
    let tmp = root.join(cache::TMP);
    if !std::fs::symlink_metadata(&tmp).is_ok_and(|m| m.is_dir()) {
        return false;
    }
    let Ok(entries) = std::fs::read_dir(&tmp) else {
        return false;
    };
    for child in entries.flatten() {
        let Ok(ft) = child.file_type() else {
            continue;
        };
        if FileKind::of(ft) != FileKind::Dir {
            continue;
        }
        let name = child.file_name().to_string_lossy().into_owned();
        if !cache::is_scratch_dir(&name) {
            continue;
        }
        let metrics = measure_entry(&child.path());
        if !is_past_grace(metrics.modified, now) {
            return true;
        }
    }
    false
}

/// Removes a regular file or real directory without following symlinks, treating `NotFound` as
/// already removed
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
