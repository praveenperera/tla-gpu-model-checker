//! `warpspec cache status|clean|prune`: reports, empties and trims the cache `check` fills,
//! through the layout `cache.rs` owns
//!
//! An entry is one child of an area's top-level directory (`models/<key>/`, `inputs/<key>.json`,
//! `targets/<hash>/`, `nvrtc/<release>/`, ...) or a top-level file such as a lock. Its size is
//! the apparent size of every file under it, without following symlinks, and its time is the
//! newest modification time of a file under it. A check rewrites `source.txt` in the model directory it
//! uses, so a model entry's time is when a check last used it

use std::collections::BTreeMap;
use std::io;
use std::path::{Path, PathBuf};
use std::time::{Duration, SystemTime, UNIX_EPOCH};

use serde::Serialize;

use crate::cache::{self, Area};

/// One entry of the cache
#[derive(Clone, Debug)]
pub struct Entry {
    pub area: Area,
    pub path: PathBuf,
    pub bytes: u64,
    pub files: u64,
    /// The newest modification time under the entry, None when none could be read
    pub modified: Option<SystemTime>,
}

/// Every entry under `root`, sorted by path; none when `root` does not exist
pub fn scan(root: &Path) -> io::Result<Vec<Entry>> {
    let top = match std::fs::read_dir(root) {
        Ok(rd) => rd,
        Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(Vec::new()),
        Err(e) => return Err(e),
    };
    let mut entries = Vec::new();
    for item in top {
        let item = item?;
        let name = item.file_name();
        let area = Area::of(&name.to_string_lossy());
        let path = item.path();
        let is_dir = item.file_type()?.is_dir();
        // an area directory holds one entry per child; anything else is one entry itself
        if is_dir && area != Area::Other {
            for child in std::fs::read_dir(&path)? {
                entries.push(entry(area, child?.path()));
            }
        } else {
            entries.push(entry(area, path));
        }
    }
    entries.sort_by(|a, b| a.path.cmp(&b.path));
    Ok(entries)
}

fn entry(area: Area, path: PathBuf) -> Entry {
    let mut e = Entry {
        area,
        path,
        bytes: 0,
        files: 0,
        modified: None,
    };
    walk(&e.path.clone(), &mut e);
    // an entry with no files has only its directory's time
    if e.modified.is_none() {
        e.modified = std::fs::symlink_metadata(&e.path)
            .and_then(|m| m.modified())
            .ok();
    }
    e
}

/// Adds the files under `path` to `e`, skipping what cannot be read or vanishes meanwhile.
/// Only files' times count, since a directory's changes whenever an entry is added to it
fn walk(path: &Path, e: &mut Entry) {
    let Ok(meta) = std::fs::symlink_metadata(path) else {
        return;
    };
    if meta.is_dir() {
        if let Ok(rd) = std::fs::read_dir(path) {
            for child in rd.flatten() {
                walk(&child.path(), e);
            }
        }
        return;
    }
    e.files += 1;
    e.bytes += meta.len();
    if let Ok(m) = meta.modified() {
        e.modified = Some(e.modified.map_or(m, |old| old.max(m)));
    }
}

/// A time as seconds since the epoch and in RFC 3339 UTC
#[derive(Clone, Debug, Serialize, PartialEq, Eq)]
pub struct Stamp {
    pub unix: u64,
    pub utc: String,
}

impl Stamp {
    pub fn of(t: SystemTime) -> Self {
        let unix = t.duration_since(UNIX_EPOCH).map_or(0, |d| d.as_secs());
        Self {
            unix,
            utc: utc(unix),
        }
    }
}

/// `secs` since the epoch as `YYYY-MM-DDTHH:MM:SSZ`
pub fn utc(secs: u64) -> String {
    let days = (secs / 86_400) as i64;
    let rem = secs % 86_400;
    // Howard Hinnant's civil_from_days
    let z = days + 719_468;
    let era = z.div_euclid(146_097);
    let doe = z.rem_euclid(146_097);
    let yoe = (doe - doe / 1460 + doe / 36_524 - doe / 146_096) / 365;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let d = doy - (153 * mp + 2) / 5 + 1;
    let m = if mp < 10 { mp + 3 } else { mp - 9 };
    let y = yoe + era * 400 + i64::from(m <= 2);
    format!(
        "{y:04}-{m:02}-{d:02}T{:02}:{:02}:{:02}Z",
        rem / 3600,
        rem % 3600 / 60,
        rem % 60
    )
}

/// `bytes` for a person: `0 B`, `512 B`, `1.5 KiB`, `2.0 GiB`
pub fn human_bytes(bytes: u64) -> String {
    const UNITS: [&str; 5] = ["KiB", "MiB", "GiB", "TiB", "PiB"];
    if bytes < 1024 {
        return format!("{bytes} B");
    }
    let mut v = bytes as f64 / 1024.0;
    let mut unit = 0;
    while v >= 1024.0 && unit + 1 < UNITS.len() {
        v /= 1024.0;
        unit += 1;
    }
    format!("{v:.1} {}", UNITS[unit])
}

/// A byte count as `warpspec cache prune --max-bytes` takes it: a number of bytes, or one
/// followed by K, M, G or T (powers of 1024, with an optional `iB` or `B`)
pub fn parse_bytes(s: &str) -> Result<u64, String> {
    let t = s.trim();
    let digits = t.find(|c: char| !c.is_ascii_digit()).unwrap_or(t.len());
    let (num, unit) = t.split_at(digits);
    let n: u64 = num
        .parse()
        .map_err(|_| format!("{s:?} is not a byte count such as 500000000, 500M or 2G"))?;
    let shift = match unit.trim().to_ascii_uppercase().as_str() {
        "" | "B" => 0,
        "K" | "KB" | "KIB" => 10,
        "M" | "MB" | "MIB" => 20,
        "G" | "GB" | "GIB" => 30,
        "T" | "TB" | "TIB" => 40,
        _ => return Err(format!("{s:?} has an unknown unit; use K, M, G or T")),
    };
    n.checked_mul(1u64 << shift)
        .ok_or_else(|| format!("{s:?} is too large"))
}

#[derive(Debug, Serialize)]
pub struct AreaStatus {
    pub name: &'static str,
    /// The top-level directories (or files) it covers
    pub dirs: Vec<&'static str>,
    pub bytes: u64,
    pub files: u64,
    pub entries: u64,
}

#[derive(Debug, Serialize)]
pub struct Status {
    pub cache_dir: PathBuf,
    pub exists: bool,
    pub total_bytes: u64,
    pub total_files: u64,
    pub entries: u64,
    pub models: u64,
    pub oldest: Option<Stamp>,
    pub newest: Option<Stamp>,
    pub areas: Vec<AreaStatus>,
}

/// What the cache at `root` holds
pub fn status(root: &Path) -> io::Result<Status> {
    let entries = scan(root)?;
    let mut by_area: BTreeMap<Area, AreaStatus> = BTreeMap::new();
    for e in &entries {
        let a = by_area.entry(e.area).or_insert_with(|| AreaStatus {
            name: e.area.name(),
            dirs: Vec::new(),
            bytes: 0,
            files: 0,
            entries: 0,
        });
        a.bytes += e.bytes;
        a.files += e.files;
        a.entries += 1;
        let top = top_name(root, &e.path);
        let top = if e.area == Area::Locks && top != cache::BUILD_LOCK {
            Some(cache::RUNTIME_LOCKS)
        } else {
            cache_static(top)
        };
        if let Some(top) = top
            && !a.dirs.contains(&top)
        {
            a.dirs.push(top);
        }
    }
    let times = entries.iter().filter_map(|e| e.modified);
    Ok(Status {
        cache_dir: root.to_path_buf(),
        exists: root.is_dir(),
        total_bytes: entries.iter().map(|e| e.bytes).sum(),
        total_files: entries.iter().map(|e| e.files).sum(),
        entries: entries.len() as u64,
        models: model_entries(&entries).count() as u64,
        oldest: times.clone().min().map(Stamp::of),
        newest: times.max().map(Stamp::of),
        areas: Area::ALL.iter().filter_map(|a| by_area.remove(a)).collect(),
    })
}

/// The first component of `path` under `root`
fn top_name<'a>(root: &Path, path: &'a Path) -> &'a str {
    path.strip_prefix(root)
        .ok()
        .and_then(|p| p.components().next())
        .and_then(|c| c.as_os_str().to_str())
        .unwrap_or("")
}

/// `name` as the layout spells it, for a static list of the directories an area covers
fn cache_static(name: &str) -> Option<&'static str> {
    Area::ALL
        .iter()
        .flat_map(|a| a.dirs())
        .chain([cache::BUILD_LOCK])
        .find(|d| *d == name)
}

/// The entries under `models/`, each one model and what was built from it
fn model_entries(entries: &[Entry]) -> impl Iterator<Item = &Entry> {
    entries.iter().filter(|e| {
        e.area == Area::Models
            && e.path
                .parent()
                .and_then(|p| p.file_name())
                .is_some_and(|n| n == cache::MODELS)
    })
}

pub fn print_status(s: &Status) {
    println!("cache directory: {}", s.cache_dir.display());
    if !s.exists {
        println!("  (does not exist yet; `warpspec check` creates it)");
        return;
    }
    println!(
        "total: {} in {} files, {} entries ({} models)",
        human_bytes(s.total_bytes),
        s.total_files,
        s.entries,
        s.models
    );
    let stamp = |t: &Option<Stamp>| t.as_ref().map_or("-", |t| t.utc.as_str()).to_string();
    println!("oldest entry: {}", stamp(&s.oldest));
    println!("newest entry: {}", stamp(&s.newest));
    for a in &s.areas {
        let dirs = if a.dirs.is_empty() {
            String::new()
        } else {
            format!(" ({})", a.dirs.join(", "))
        };
        println!(
            "  {:<8} {:>10}  {:>6} entries{dirs}",
            a.name,
            human_bytes(a.bytes),
            a.entries
        );
    }
}

/// What `warpspec cache clean` removes
#[derive(Clone, Copy, Debug, Default)]
pub struct CleanSelection {
    pub models: bool,
    pub target: bool,
    pub nvrtc: bool,
    pub all: bool,
}

impl CleanSelection {
    /// With `--all`, every area warpspec writes; with any of `--models`, `--target` and
    /// `--nvrtc`, only those; with none, every area but the downloaded NVRTC. Lock files and
    /// anything warpspec does not write are never removed
    pub fn areas(self) -> Vec<Area> {
        let everything = [
            Area::Models,
            Area::Build,
            Area::Runtime,
            Area::Kernels,
            Area::Nvrtc,
            Area::Scratch,
        ];
        if self.all {
            return everything.to_vec();
        }
        if self.models || self.target || self.nvrtc {
            return [
                (self.models, Area::Models),
                (self.target, Area::Build),
                (self.nvrtc, Area::Nvrtc),
            ]
            .into_iter()
            .filter_map(|(on, a)| on.then_some(a))
            .collect();
        }
        everything
            .into_iter()
            .filter(|a| *a != Area::Nvrtc)
            .collect()
    }
}

#[derive(Debug, Serialize)]
pub struct Removed {
    pub path: PathBuf,
    pub area: &'static str,
    pub bytes: u64,
    /// When the entry was last modified (for a model, last used)
    pub last_used: Option<Stamp>,
}

#[derive(Debug, Serialize)]
pub struct Failed {
    pub path: PathBuf,
    pub error: String,
}

#[derive(Debug, Serialize)]
pub struct Clean {
    pub cache_dir: PathBuf,
    pub exists: bool,
    pub areas: Vec<&'static str>,
    pub removed: Vec<Removed>,
    pub removed_count: u64,
    pub freed_bytes: u64,
    pub failed: Vec<Failed>,
}

/// Removes the top-level directories of `areas` from the cache at `root`, which may not exist
pub fn clean(root: &Path, areas: &[Area]) -> Clean {
    let mut out = Clean {
        cache_dir: root.to_path_buf(),
        exists: root.is_dir(),
        areas: areas.iter().map(|a| a.name()).collect(),
        removed: Vec::new(),
        removed_count: 0,
        freed_bytes: 0,
        failed: Vec::new(),
    };
    for area in areas {
        for dir in area.dirs() {
            let path = root.join(dir);
            if std::fs::symlink_metadata(&path).is_err() {
                continue;
            }
            let e = entry(*area, path);
            remove(e, &mut out.removed, &mut out.failed);
        }
    }
    out.removed_count = out.removed.len() as u64;
    out.freed_bytes = out.removed.iter().map(|r| r.bytes).sum();
    out
}

fn remove(e: Entry, removed: &mut Vec<Removed>, failed: &mut Vec<Failed>) {
    let res = match std::fs::symlink_metadata(&e.path) {
        Ok(m) if m.is_dir() => std::fs::remove_dir_all(&e.path),
        Ok(_) => std::fs::remove_file(&e.path),
        Err(err) => Err(err),
    };
    match res {
        Ok(()) => removed.push(Removed {
            path: e.path,
            area: e.area.name(),
            bytes: e.bytes,
            last_used: e.modified.map(Stamp::of),
        }),
        Err(err) => failed.push(Failed {
            path: e.path,
            error: err.to_string(),
        }),
    }
}

pub fn print_clean(c: &Clean) {
    if !c.exists {
        println!(
            "cache directory {} does not exist; nothing to clean",
            c.cache_dir.display()
        );
        return;
    }
    for r in &c.removed {
        println!("removed {} ({})", r.path.display(), human_bytes(r.bytes));
    }
    for f in &c.failed {
        eprintln!(
            "warpspec: could not remove {}: {}",
            f.path.display(),
            f.error
        );
    }
    println!(
        "cleaned {} ({}): removed {} entries, freed {}",
        c.cache_dir.display(),
        c.areas.join(", "),
        c.removed_count,
        human_bytes(c.freed_bytes)
    );
}

/// Which model entries `warpspec cache prune` keeps
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Limit {
    /// Those used within this long
    MaxAge(Duration),
    /// The most recently used that fit in this many bytes together
    MaxBytes(u64),
}

#[derive(Debug, Serialize)]
pub struct Prune {
    pub cache_dir: PathBuf,
    pub dry_run: bool,
    pub max_age_days: Option<u64>,
    pub max_bytes: Option<u64>,
    pub removed: Vec<Removed>,
    pub removed_count: u64,
    pub freed_bytes: u64,
    pub remaining_count: u64,
    pub remaining_bytes: u64,
    pub failed: Vec<Failed>,
}

/// Removes model entries from the cache at `root`, least recently used first, until the rest
/// are within `limit`; with `dry_run`, only says which
pub fn prune(root: &Path, limit: Limit, dry_run: bool, now: SystemTime) -> io::Result<Prune> {
    let entries = scan(root)?;
    let mut models: Vec<Entry> = model_entries(&entries).cloned().collect();
    // least recently used first; an entry with no readable time goes first
    models.sort_by_key(|e| (e.modified, e.path.clone()));
    let mut total: u64 = models.iter().map(|e| e.bytes).sum();
    let evict: Vec<bool> = models
        .iter()
        .map(|e| match limit {
            Limit::MaxAge(age) => {
                let cutoff = now.checked_sub(age).unwrap_or(UNIX_EPOCH);
                e.modified.is_none_or(|m| m < cutoff)
            }
            Limit::MaxBytes(max) => {
                let over = total > max;
                if over {
                    total -= e.bytes;
                }
                over
            }
        })
        .collect();
    let (max_age_days, max_bytes) = match limit {
        Limit::MaxAge(d) => (Some(d.as_secs() / 86_400), None),
        Limit::MaxBytes(b) => (None, Some(b)),
    };
    let mut out = Prune {
        cache_dir: root.to_path_buf(),
        dry_run,
        max_age_days,
        max_bytes,
        removed: Vec::new(),
        removed_count: 0,
        freed_bytes: 0,
        remaining_count: 0,
        remaining_bytes: 0,
        failed: Vec::new(),
    };
    for (e, evict) in models.into_iter().zip(evict) {
        if !evict {
            out.remaining_count += 1;
            out.remaining_bytes += e.bytes;
        } else if dry_run {
            out.removed.push(Removed {
                area: e.area.name(),
                bytes: e.bytes,
                last_used: e.modified.map(Stamp::of),
                path: e.path,
            });
        } else {
            let failed_before = out.failed.len();
            let bytes = e.bytes;
            remove(e, &mut out.removed, &mut out.failed);
            if out.failed.len() > failed_before {
                out.remaining_count += 1;
                out.remaining_bytes += bytes;
            }
        }
    }
    out.removed_count = out.removed.len() as u64;
    out.freed_bytes = out.removed.iter().map(|r| r.bytes).sum();
    Ok(out)
}

pub fn print_prune(p: &Prune) {
    let verb = if p.dry_run { "would remove" } else { "removed" };
    for r in &p.removed {
        let when = r.last_used.as_ref().map_or("-", |t| t.utc.as_str());
        println!(
            "{verb} {} ({}, last used {when})",
            r.path.display(),
            human_bytes(r.bytes)
        );
    }
    for f in &p.failed {
        eprintln!(
            "warpspec: could not remove {}: {}",
            f.path.display(),
            f.error
        );
    }
    let freed = if p.dry_run { "would free" } else { "freed" };
    println!(
        "{verb} {} models, {freed} {}; {} models ({}) remain",
        p.removed_count,
        human_bytes(p.freed_bytes),
        p.remaining_count,
        human_bytes(p.remaining_bytes)
    );
}

#[cfg(test)]
mod tests {
    use super::{CleanSelection, human_bytes, parse_bytes, utc};
    use crate::cache::Area;

    #[test]
    fn times_print_as_utc() {
        assert_eq!(utc(0), "1970-01-01T00:00:00Z");
        assert_eq!(utc(951_782_400), "2000-02-29T00:00:00Z");
        assert_eq!(utc(1_796_342_399), "2026-12-03T23:59:59Z");
    }

    #[test]
    fn byte_counts_parse_and_print() {
        assert_eq!(parse_bytes("1500"), Ok(1500));
        assert_eq!(parse_bytes("2K"), Ok(2048));
        assert_eq!(parse_bytes("3MiB"), Ok(3 << 20));
        assert_eq!(parse_bytes("1g"), Ok(1 << 30));
        assert!(parse_bytes("lots").is_err());
        assert!(parse_bytes("5Q").is_err());
        assert_eq!(human_bytes(512), "512 B");
        assert_eq!(human_bytes(1536), "1.5 KiB");
        assert_eq!(human_bytes(3 << 30), "3.0 GiB");
    }

    #[test]
    fn clean_keeps_nvrtc_unless_asked() {
        let default = CleanSelection::default().areas();
        assert!(default.contains(&Area::Models) && default.contains(&Area::Build));
        assert!(!default.contains(&Area::Nvrtc));
        let all = CleanSelection {
            all: true,
            ..Default::default()
        };
        assert!(all.areas().contains(&Area::Nvrtc));
        let only = CleanSelection {
            nvrtc: true,
            ..Default::default()
        };
        assert_eq!(only.areas(), vec![Area::Nvrtc]);
    }
}
