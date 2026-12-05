//! `warpspec cache status|clean|prune`: reports, empties and trims the cache `check` fills,
//! through the layout `cache.rs` owns
//!
//! An entry is one child of an area's top-level directory (`models/<key>/`, `inputs/<key>.json`,
//! `targets/<hash>/`, `nvrtc/<release>/`, ...) or a top-level file such as a lock. Only an entry
//! named as warpspec names it belongs to an area (`cache::child_area`); anything else, such as
//! a user's file under `models/`, a symlink, or a directory `--cache-dir` named by mistake, is
//! `other`, which `clean` and `prune` never delete, as they never delete locks or `nvrtc/`
//! (unless `--nvrtc` / `--all` is passed to `clean`). Both `clean` and `prune` take the cache's
//! in-use lock exclusively first, and refuse while any check holds it.
//!
//! An entry's size is the apparent size of every file under it, without following symlinks,
//! and its time is the newest modification time of a file under it. A check rewrites
//! `source.txt` in the model directory it uses, so a model entry's time is when a check last
//! used it

use std::collections::{BTreeMap, BTreeSet};
use std::io;
use std::path::{Path, PathBuf};
use std::time::{Duration, SystemTime, UNIX_EPOCH};

use serde::Serialize;

use crate::cache::{
    self, ActiveVersions, Area, CacheLimit, CachePolicy, FileKind, Maintenance, Retention,
};

pub use crate::cache::parse_bytes;

/// The cache root as the commands find it: absent, or a directory. A path that exists as
/// anything else, or a symlink to nothing, is refused when parsed
#[derive(Clone, Debug)]
pub enum Root {
    Missing(PathBuf),
    Dir(PathBuf),
}

impl Root {
    pub fn open(path: PathBuf) -> Result<Self, String> {
        match std::fs::metadata(&path) {
            Ok(m) if m.is_dir() => Ok(Self::Dir(path)),
            Ok(_) => Err(format!(
                "the cache directory {} is not a directory",
                path.display()
            )),
            Err(e) if e.kind() == io::ErrorKind::NotFound => {
                if std::fs::symlink_metadata(&path).is_ok() {
                    Err(format!(
                        "the cache directory {} is a symlink to nothing",
                        path.display()
                    ))
                } else {
                    Ok(Self::Missing(path))
                }
            }
            Err(e) => Err(format!("read {}: {e}", path.display())),
        }
    }

    pub fn path(&self) -> &Path {
        match self {
            Self::Missing(p) | Self::Dir(p) => p,
        }
    }

    fn exists(&self) -> bool {
        matches!(self, Self::Dir(_))
    }
}

/// `path` for a report, which a path that is not UTF-8 must not stop
fn shown(path: &Path) -> String {
    path.to_string_lossy().into_owned()
}

/// One entry of the cache
#[derive(Clone, Debug)]
pub struct Entry {
    pub area: Area,
    /// The top-level name it is under, or is
    pub top: String,
    pub path: PathBuf,
    pub bytes: u64,
    pub files: u64,
    /// The newest modification time under the entry, None when none could be read
    pub modified: Option<SystemTime>,
}

/// Every entry under `root`, sorted by path; none when `root` is missing
pub fn scan(root: &Root) -> io::Result<Vec<Entry>> {
    let Root::Dir(dir) = root else {
        return Ok(Vec::new());
    };
    let mut entries = Vec::new();
    for item in std::fs::read_dir(dir)? {
        let item = item?;
        let top = item.file_name().to_string_lossy().into_owned();
        let path = item.path();
        // not followed: a symlink is one entry of its own
        let kind = FileKind::of(item.file_type()?);
        match (kind, Area::of_dir(&top)) {
            // legacy `target/` is classified atomically as one build unit when it carries
            // warpspec ownership evidence, else kept whole as `other`
            (FileKind::Dir, Some(_)) if top == cache::LEGACY_TARGET => {
                let area = if cache::is_legacy_target(dir, &path) {
                    Area::Build
                } else {
                    Area::Other
                };
                entries.push(entry(area, top, path));
            }
            // an area directory holds one entry per child
            (FileKind::Dir, Some(_)) => {
                let children = match std::fs::read_dir(&path) {
                    Ok(rd) => rd,
                    Err(e) if e.kind() == io::ErrorKind::NotFound => continue,
                    Err(e) => return Err(e),
                };
                for child in children {
                    let child = match child {
                        Ok(c) => c,
                        Err(e) if e.kind() == io::ErrorKind::NotFound => continue,
                        Err(e) => return Err(e),
                    };
                    let name = child.file_name().to_string_lossy().into_owned();
                    let child_kind = match child.file_type() {
                        Ok(ft) => FileKind::of(ft),
                        Err(e) if e.kind() == io::ErrorKind::NotFound => continue,
                        Err(e) => return Err(e),
                    };
                    let child_path = child.path();
                    let area = cache::child_area(&top, &name, child_kind, &child_path);
                    entries.push(entry(area, top.clone(), child_path));
                }
            }
            (FileKind::Dir, None) => entries.push(entry(Area::Other, top, path)),
            (FileKind::File, _) => {
                let area = Area::of_file(&top);
                entries.push(entry(area, top, path));
            }
            (FileKind::Special, _) => {
                entries.push(entry(Area::Other, top, path));
            }
        }
    }
    entries.sort_by(|a, b| a.path.cmp(&b.path));
    Ok(entries)
}

fn entry(area: Area, top: String, path: PathBuf) -> Entry {
    let metrics = cache::evict::measure_entry(&path);
    Entry {
        area,
        top,
        path,
        bytes: metrics.bytes,
        files: metrics.files,
        modified: metrics.modified,
    }
}

impl From<cache::evict::ManagedEntry> for Entry {
    fn from(e: cache::evict::ManagedEntry) -> Self {
        Self {
            area: e.area,
            top: e.top.to_string(),
            path: e.path,
            bytes: e.metrics.bytes,
            files: e.metrics.files,
            modified: e.metrics.modified,
        }
    }
}

/// Whether `e` is a generated model, `models/<key>/`
fn is_model(e: &Entry) -> bool {
    e.area == Area::Models && e.top == cache::MODELS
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

/// `warpspec cache prune --max-age`: whole days, as a duration that fits
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MaxAge {
    pub days: u64,
    pub age: Duration,
}

pub fn parse_days(s: &str) -> Result<MaxAge, String> {
    let days: u64 = s
        .trim()
        .parse()
        .map_err(|_| format!("{s:?} is not a whole number of days"))?;
    let secs = days
        .checked_mul(86_400)
        .ok_or_else(|| format!("{s:?} days is too long"))?;
    Ok(MaxAge {
        days,
        age: Duration::from_secs(secs),
    })
}

/// Configured cap state reported by `warpspec cache status`
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
#[serde(tag = "mode", rename_all = "snake_case")]
pub enum CapStatus {
    Bounded { bytes: u64 },
    Unlimited,
    Invalid { error: String },
}

impl CapStatus {
    fn from_result(res: Result<CacheLimit, String>) -> Self {
        match res {
            Ok(CacheLimit::Bytes(bytes)) => Self::Bounded { bytes },
            Ok(CacheLimit::Unlimited) => Self::Unlimited,
            Err(error) => Self::Invalid { error },
        }
    }

    fn bytes(&self) -> Option<u64> {
        match self {
            Self::Bounded { bytes } => Some(*bytes),
            Self::Unlimited | Self::Invalid { .. } => None,
        }
    }
}

#[derive(Debug, Serialize)]
pub struct AreaStatus {
    pub name: &'static str,
    /// Whether this area counts toward the managed cache cap and is subject to auto-eviction
    pub managed: bool,
    /// The top-level directories (or files) its entries are in
    pub dirs: Vec<String>,
    pub bytes: u64,
    pub files: u64,
    pub entries: u64,
}

#[derive(Debug, Serialize)]
pub struct Status {
    pub cache_dir: String,
    pub exists: bool,
    pub total_bytes: u64,
    /// Bytes across all managed (auto-evictable) areas
    pub managed_bytes: u64,
    /// Bytes across non-evicted areas (`nvrtc/`, `tmp/`, `spill/`, locks, foreign files)
    pub non_evicted_bytes: u64,
    /// Bytes of downloaded NVRTC (`nvrtc/`), which auto-eviction and `prune` never remove
    pub nvrtc_bytes: u64,
    pub total_files: u64,
    pub entries: u64,
    pub models: u64,
    /// Configured total managed cache cap in bytes (`WARPSPEC_CACHE_MAX`, default 128 MiB),
    /// None when set to `unlimited` or invalid
    pub max_bytes: Option<u64>,
    /// Full state of the configured total managed cache cap
    pub cap: CapStatus,
    /// Effective compiled-code budget (`code/`), None when unlimited or invalid
    pub code_max_bytes: Option<u64>,
    /// Explicit `WARPSPEC_CODE_CACHE_MAX` setting when present in the environment
    #[serde(skip_serializing_if = "Option::is_none")]
    pub code_cap: Option<CapStatus>,
    pub oldest: Option<Stamp>,
    pub newest: Option<Stamp>,
    pub areas: Vec<AreaStatus>,
}

/// What the cache at `root` holds, derived from a single measured traversal so total,
/// per-area, managed and non-evicted counters always agree within one response
pub fn status(root: &Root) -> io::Result<Status> {
    let entries = scan(root)?;
    let mut by_area: BTreeMap<Area, (u64, u64, u64, BTreeSet<String>)> = BTreeMap::new();
    let mut managed_bytes = 0u64;
    let mut non_evicted_bytes = 0u64;
    let mut nvrtc_bytes = 0u64;
    for e in &entries {
        let a = by_area.entry(e.area).or_default();
        a.0 = a.0.saturating_add(e.bytes);
        a.1 = a.1.saturating_add(e.files);
        a.2 = a.2.saturating_add(1);
        let top = if e.area == Area::Locks && e.top.starts_with("runtime-") {
            cache::RUNTIME_LOCKS.to_string()
        } else {
            e.top.clone()
        };
        a.3.insert(top);
        if e.area.is_managed() {
            managed_bytes = managed_bytes.saturating_add(e.bytes);
        } else {
            non_evicted_bytes = non_evicted_bytes.saturating_add(e.bytes);
            if e.area == Area::Nvrtc {
                nvrtc_bytes = nvrtc_bytes.saturating_add(e.bytes);
            }
        }
    }
    let total_res = CachePolicy::resolve_total(None);
    let code_res = CachePolicy::resolve_code();
    let cap = CapStatus::from_result(total_res.clone());
    let max_bytes = cap.bytes();
    let code_cap = match &code_res {
        Ok(Some(limit)) => Some(CapStatus::from_result(Ok(*limit))),
        Ok(None) => None,
        Err(error) => Some(CapStatus::Invalid {
            error: error.clone(),
        }),
    };
    let code_max_bytes = match (total_res, code_res) {
        (Ok(total), Ok(code)) => CachePolicy { total, code }.effective_code_bytes(),
        _ => None,
    };
    let times = entries.iter().filter_map(|e| e.modified);
    Ok(Status {
        cache_dir: shown(root.path()),
        exists: root.exists(),
        total_bytes: entries
            .iter()
            .fold(0u64, |acc, e| acc.saturating_add(e.bytes)),
        managed_bytes,
        non_evicted_bytes,
        nvrtc_bytes,
        total_files: entries
            .iter()
            .fold(0u64, |acc, e| acc.saturating_add(e.files)),
        entries: entries.len() as u64,
        models: entries.iter().filter(|e| is_model(e)).count() as u64,
        max_bytes,
        cap,
        code_max_bytes,
        code_cap,
        oldest: times.clone().min().map(Stamp::of),
        newest: times.max().map(Stamp::of),
        areas: Area::ALL
            .iter()
            .filter_map(|a| {
                let (bytes, files, entries, dirs) = by_area.remove(a)?;
                Some(AreaStatus {
                    name: a.name(),
                    managed: a.is_managed(),
                    dirs: dirs.into_iter().collect(),
                    bytes,
                    files,
                    entries,
                })
            })
            .collect(),
    })
}

pub fn print_status(s: &Status) {
    println!("cache directory: {}", s.cache_dir);
    let cap_text = match &s.cap {
        CapStatus::Bounded { bytes } => format!("{} cap ({})", human_bytes(*bytes), cache::ENV_MAX),
        CapStatus::Unlimited => format!("unlimited ({})", cache::ENV_MAX),
        CapStatus::Invalid { error } => format!("invalid ({error})"),
    };
    if !s.exists {
        println!("  (does not exist yet; `warpspec check` creates it)");
        println!("managed cache cap: {cap_text}");
        return;
    }
    println!(
        "total: {} in {} files, {} entries ({} models)",
        human_bytes(s.total_bytes),
        s.total_files,
        s.entries,
        s.models
    );
    println!("managed: {} / {cap_text}", human_bytes(s.managed_bytes));
    if let Some(code_cap) = &s.code_cap {
        let desc = match code_cap {
            CapStatus::Bounded { bytes: 0 } => "off (0)".to_string(),
            CapStatus::Bounded { bytes } => human_bytes(*bytes),
            CapStatus::Unlimited => "unlimited".to_string(),
            CapStatus::Invalid { error } => format!("invalid ({error})"),
        };
        println!(
            "compiled code cap ({}): {desc}",
            crate::zero_rustc::code_cache::ENV_MAX
        );
    }
    println!(
        "non-evicted: {} (nvrtc: {}, never evicted)",
        human_bytes(s.non_evicted_bytes),
        human_bytes(s.nvrtc_bytes)
    );
    let stamp = |t: &Option<Stamp>| t.as_ref().map_or("-", |t| t.utc.as_str()).to_string();
    println!("oldest entry: {}", stamp(&s.oldest));
    println!("newest entry: {}", stamp(&s.newest));
    for a in &s.areas {
        let tag = if a.managed {
            "managed"
        } else {
            "never evicted"
        };
        println!(
            "  {:<8} {:>10}  {:>6} entries ({}) [{tag}]",
            a.name,
            human_bytes(a.bytes),
            a.entries,
            a.dirs.join(", ")
        );
    }
}

/// What `warpspec cache clean` removes
#[derive(Clone, Copy, Debug, Default)]
pub struct CleanSelection {
    pub models: bool,
    pub code: bool,
    pub target: bool,
    pub nvrtc: bool,
    pub all: bool,
}

impl CleanSelection {
    /// With `--all`, every area warpspec writes; with any of `--models`, `--code`, `--target`
    /// and `--nvrtc`, only those; with none, every area but the downloaded NVRTC. Locks and
    /// `other` entries are in none
    pub fn areas(self) -> Vec<Area> {
        let everything = [
            Area::Models,
            Area::Code,
            Area::Build,
            Area::Runtime,
            Area::Kernels,
            Area::Digests,
            Area::Nvrtc,
            Area::Scratch,
        ];
        if self.all {
            return everything.to_vec();
        }
        if self.models || self.code || self.target || self.nvrtc {
            return [
                (self.models, Area::Models),
                (self.code, Area::Code),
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
    pub path: String,
    pub area: &'static str,
    pub bytes: u64,
    /// When the entry was last modified (for a model, last used)
    pub last_used: Option<Stamp>,
}

impl Removed {
    fn of(e: &Entry) -> Self {
        Self {
            path: shown(&e.path),
            area: e.area.name(),
            bytes: e.bytes,
            last_used: e.modified.map(Stamp::of),
        }
    }
}

#[derive(Debug, Serialize)]
pub struct Failed {
    pub path: String,
    pub error: String,
}

#[derive(Debug, Serialize)]
pub struct Clean {
    pub cache_dir: String,
    pub exists: bool,
    pub areas: Vec<&'static str>,
    /// Why nothing, or not every area, was cleaned: a check using the cache, or an NVRTC
    /// install in progress
    pub refused: Option<String>,
    pub removed: Vec<Removed>,
    pub removed_count: u64,
    pub freed_bytes: u64,
    pub failed: Vec<Failed>,
}

impl Clean {
    pub fn complete(&self) -> bool {
        self.refused.is_none() && self.failed.is_empty()
    }
}

const BUSY: &str = "a warpspec process is using the cache; run this again once it finishes";

/// Removes the entries of `areas` from the cache at `root`, which may be missing
pub fn clean(root: &Root, areas: &[Area]) -> io::Result<Clean> {
    let mut out = Clean {
        cache_dir: shown(root.path()),
        exists: root.exists(),
        areas: areas.iter().map(|a| a.name()).collect(),
        refused: None,
        removed: Vec::new(),
        removed_count: 0,
        freed_bytes: 0,
        failed: Vec::new(),
    };
    let Root::Dir(dir) = root else {
        return Ok(out);
    };
    let _held = match cache::maintenance(dir)? {
        Maintenance::Held(f) => f,
        Maintenance::Busy => {
            out.refused = Some(BUSY.to_string());
            return Ok(out);
        }
    };
    let mut areas = areas.to_vec();
    // an install renames into nvrtc/ under its own lock, which a process that did not
    // locate the cache could hold
    let mut _nvrtc = None;
    if areas.contains(&Area::Nvrtc) {
        match nvrtc_lock(dir)? {
            Some(Maintenance::Busy) => {
                areas.retain(|a| *a != Area::Nvrtc);
                out.refused = Some("an NVRTC install is in progress, so nvrtc/ was kept".into());
            }
            held => _nvrtc = held,
        }
    }
    for e in scan(root)?.into_iter().filter(|e| areas.contains(&e.area)) {
        remove(&e, &mut out.removed, &mut out.failed);
    }
    // the area directories go too once nothing else is left in them (never removing a symlink)
    for top in areas.iter().flat_map(|a| a.dirs()) {
        let top_path = dir.join(top);
        if std::fs::symlink_metadata(&top_path).is_ok_and(|m| m.is_dir()) {
            let _ = std::fs::remove_dir(&top_path);
        }
    }
    out.removed_count = out.removed.len() as u64;
    out.freed_bytes = out
        .removed
        .iter()
        .fold(0u64, |acc, r| acc.saturating_add(r.bytes));
    Ok(out)
}

/// `nvrtc/install.lock` taken without waiting, when `nvrtc/` exists as a real directory
fn nvrtc_lock(dir: &Path) -> io::Result<Option<Maintenance>> {
    let nvrtc = dir.join(cache::NVRTC);
    if !std::fs::symlink_metadata(&nvrtc).is_ok_and(|m| m.is_dir()) {
        return Ok(None);
    }
    let lock_path = nvrtc.join(cache::NVRTC_INSTALL_LOCK);
    if let Ok(meta) = std::fs::symlink_metadata(&lock_path)
        && !meta.is_file()
    {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            format!("{} is not a regular file", lock_path.display()),
        ));
    }
    let file = std::fs::File::options()
        .create(true)
        .truncate(false)
        .write(true)
        .open(&lock_path)?;
    match file.try_lock() {
        Ok(()) => Ok(Some(Maintenance::Held(vec![file]))),
        Err(std::fs::TryLockError::WouldBlock) => Ok(Some(Maintenance::Busy)),
        Err(std::fs::TryLockError::Error(e)) => Err(e),
    }
}

fn remove(e: &Entry, removed: &mut Vec<Removed>, failed: &mut Vec<Failed>) -> bool {
    debug_assert!(!matches!(e.area, Area::Locks | Area::Other));
    let res = match std::fs::symlink_metadata(&e.path) {
        Ok(m) if m.is_symlink() => Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            "refusing to remove a symlink",
        )),
        Ok(m) if m.is_dir() => std::fs::remove_dir_all(&e.path),
        Ok(m) if m.is_file() => std::fs::remove_file(&e.path),
        Ok(_) => Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            "refusing to remove a non-regular file",
        )),
        Err(err) => Err(err),
    };
    match res {
        Ok(()) => {
            removed.push(Removed::of(e));
            true
        }
        Err(err) => {
            failed.push(Failed {
                path: shown(&e.path),
                error: err.to_string(),
            });
            false
        }
    }
}

pub fn print_clean(c: &Clean) {
    if !c.exists {
        println!(
            "cache directory {} does not exist; nothing to clean",
            c.cache_dir
        );
        return;
    }
    for r in &c.removed {
        println!("removed {} ({})", r.path, human_bytes(r.bytes));
    }
    for f in &c.failed {
        eprintln!("warpspec: could not remove {}: {}", f.path, f.error);
    }
    if let Some(why) = &c.refused {
        eprintln!("warpspec: {why}");
    }
    println!(
        "cleaned {} ({}): removed {} entries, freed {}",
        c.cache_dir,
        c.areas.join(", "),
        c.removed_count,
        human_bytes(c.freed_bytes)
    );
}

/// Which managed cache entries `warpspec cache prune` keeps
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Limit {
    /// Those used within this long
    MaxAge(MaxAge),
    /// The most recently used that fit in this many bytes together
    MaxBytes(u64),
}

#[derive(Debug, Serialize)]
pub struct Prune {
    pub cache_dir: String,
    pub dry_run: bool,
    pub max_age_days: Option<u64>,
    pub max_bytes: Option<u64>,
    /// Why nothing was pruned: a check using the cache
    pub refused: Option<String>,
    pub removed: Vec<Removed>,
    pub removed_count: u64,
    pub freed_bytes: u64,
    /// Managed entries left, the active `runtime/`/`bundled/` trees and live partial files
    /// that prune never removes included
    pub remaining_count: u64,
    /// Managed bytes left, as `cache status` reports `managed_bytes`
    pub remaining_bytes: u64,
    pub failed: Vec<Failed>,
}

impl Prune {
    pub fn complete(&self) -> bool {
        self.refused.is_none() && self.failed.is_empty()
    }
}

/// Removes managed cache entries (`models/`, `code/`, `inputs/`, `ptx/`, `cuda/`, `digests/`,
/// `targets/`, `target-oxide/`, legacy `target/`, stale `runtime/` and `bundled/`) from the
/// cache at `root` until the rest fit `limit`, never touching `nvrtc/`, active
/// `runtime/`/`bundled/`, `tmp/`, `spill/`, locks or foreign files; with `dry_run`, only says
/// which
pub fn prune(root: &Root, limit: Limit, dry_run: bool, now: SystemTime) -> io::Result<Prune> {
    let (max_age_days, max_bytes) = match limit {
        Limit::MaxAge(a) => (Some(a.days), None),
        Limit::MaxBytes(b) => (None, Some(b)),
    };
    let mut out = Prune {
        cache_dir: shown(root.path()),
        dry_run,
        max_age_days,
        max_bytes,
        refused: None,
        removed: Vec::new(),
        removed_count: 0,
        freed_bytes: 0,
        remaining_count: 0,
        remaining_bytes: 0,
        failed: Vec::new(),
    };
    let _held = match root {
        Root::Dir(dir) if !dry_run => match cache::maintenance(dir)? {
            Maintenance::Held(f) => Some(f),
            Maintenance::Busy => {
                out.refused = Some(BUSY.to_string());
                return Ok(out);
            }
        },
        _ => None,
    };
    let entries = match root {
        Root::Dir(dir) => cache::evict::managed_entries(dir, now, &ActiveVersions::current()),
        Root::Missing(_) => Vec::new(),
    };
    // every managed entry counts toward the cap, as `cache status` and the trim after a check
    // count it, but only the prunable ones are ever removed
    let mut total = cache::evict::total_bytes(&entries);
    let mut candidates: Vec<(Retention, Entry)> = Vec::new();
    for e in entries {
        if e.retention.is_prunable() {
            candidates.push((e.retention, Entry::from(e)));
        } else {
            out.remaining_count = out.remaining_count.saturating_add(1);
            out.remaining_bytes = out.remaining_bytes.saturating_add(e.metrics.bytes);
        }
    }
    // for byte limits, stale version entries go first, then least recently used;
    // for age limits, least recently used first (unreadable times first)
    match limit {
        Limit::MaxBytes(_) => candidates.sort_by(|(ra, a), (rb, b)| {
            (*ra != Retention::StaleVersion)
                .cmp(&(*rb != Retention::StaleVersion))
                .then_with(|| a.modified.cmp(&b.modified))
                .then_with(|| a.path.cmp(&b.path))
        }),
        Limit::MaxAge(_) => candidates.sort_by(|(_, a), (_, b)| {
            a.modified
                .cmp(&b.modified)
                .then_with(|| a.path.cmp(&b.path))
        }),
    }
    let cutoff = |age: Duration| now.checked_sub(age).unwrap_or(UNIX_EPOCH);
    for (_, e) in candidates {
        let evict = match limit {
            Limit::MaxAge(a) => e.modified.is_none_or(|m| m < cutoff(a.age)),
            Limit::MaxBytes(max) => total > max,
        };
        let gone = evict
            && if dry_run {
                out.removed.push(Removed::of(&e));
                true
            } else {
                remove(&e, &mut out.removed, &mut out.failed)
            };
        if gone {
            total = total.saturating_sub(e.bytes);
        } else {
            out.remaining_count = out.remaining_count.saturating_add(1);
            out.remaining_bytes = out.remaining_bytes.saturating_add(e.bytes);
        }
    }
    out.removed_count = out.removed.len() as u64;
    out.freed_bytes = out
        .removed
        .iter()
        .fold(0u64, |acc, r| acc.saturating_add(r.bytes));
    Ok(out)
}

pub fn print_prune(p: &Prune) {
    if let Some(why) = &p.refused {
        eprintln!("warpspec: {why}");
        return;
    }
    let verb = if p.dry_run { "would remove" } else { "removed" };
    for r in &p.removed {
        let when = r.last_used.as_ref().map_or("-", |t| t.utc.as_str());
        println!(
            "{verb} {} ({}, last used {when})",
            r.path,
            human_bytes(r.bytes)
        );
    }
    for f in &p.failed {
        eprintln!("warpspec: could not remove {}: {}", f.path, f.error);
    }
    let freed = if p.dry_run { "would free" } else { "freed" };
    println!(
        "{verb} {} entries, {freed} {}; {} entries ({}) remain",
        p.removed_count,
        human_bytes(p.freed_bytes),
        p.remaining_count,
        human_bytes(p.remaining_bytes)
    );
}

#[cfg(test)]
mod tests {
    use super::{CleanSelection, human_bytes, parse_bytes, parse_days, utc};
    use crate::cache::Area;

    #[test]
    fn times_print_as_utc() {
        assert_eq!(utc(0), "1970-01-01T00:00:00Z");
        assert_eq!(utc(951_782_400), "2000-02-29T00:00:00Z");
        assert_eq!(utc(1_796_342_399), "2026-12-03T23:59:59Z");
    }

    #[test]
    fn byte_counts_and_days_parse() {
        assert_eq!(parse_bytes("1500"), Ok(1500));
        assert_eq!(parse_bytes("2K"), Ok(2048));
        assert_eq!(parse_bytes("3MiB"), Ok(3 << 20));
        assert_eq!(parse_bytes("1g"), Ok(1 << 30));
        assert!(parse_bytes("lots").is_err());
        assert!(parse_bytes("5Q").is_err());
        assert!(parse_bytes("99999999999T").is_err());
        assert_eq!(human_bytes(512), "512 B");
        assert_eq!(human_bytes(1536), "1.5 KiB");
        assert_eq!(human_bytes(3 << 30), "3.0 GiB");
        assert_eq!(parse_days("7").map(|d| d.age.as_secs()), Ok(7 * 86_400));
        assert!(parse_days("144115188075855872").is_err());
        assert!(parse_days("-1").is_err());
    }

    #[test]
    fn clean_keeps_nvrtc_unless_asked() {
        let default = CleanSelection::default().areas();
        assert!(default.contains(&Area::Models) && default.contains(&Area::Build));
        assert!(default.contains(&Area::Digests));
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
