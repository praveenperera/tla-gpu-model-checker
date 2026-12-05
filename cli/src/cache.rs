//! The on-disk cache: `runtime/<hash>/` holds the embedded host sources, written when a runner
//! is first built with rustc, `bundled/<hash>/` the generator's bundled modules, `models/<key>/`
//! one generated model and its compiled runner, `inputs/<key>.json` what the generator wrote
//! for one set of inputs, `digests/` the SHA-256 of the generator executable the input keys
//! cover, and `targets/<hash>/` the cargo build directory every runner built from runtime
//! `<hash>` shares, where the host library compiles once and a new model recompiles only the
//! runner binary. `code/` holds the native code Cranelift compiled for each model
//! (`zero_rustc::code_cache`), `ptx/` and `cuda/` compiled GPU kernels, `target-oxide/`
//! cuda-oxide's build directory, `nvrtc/` the NVRTC `warpspec install-nvrtc` downloads,
//! `spill/` a search's spilled states and `tmp/` scratch space.
//!
//! All managed cache areas (`models/`, `inputs/`, `code/`, `targets/`, `target-oxide/`,
//! `target/`, `runtime/`, `bundled/`, `ptx/`, `cuda/`, `digests/`) are kept within a unified
//! budget (`DEFAULT_MAX` = 128 MiB, configurable via `WARPSPEC_CACHE_MAX` or `--cache-max`).
//! A session that wrote to them trims them when it ends, only while no other process of any
//! version holds the cache ([`Cache`], [`evict`]). Downloaded `nvrtc/`, lock files, scratch and
//! spill directories, live partial files, entries the session used and foreign files are never
//! evicted

pub mod evict;

use std::collections::BTreeSet;
use std::fs::File;
use std::io::Read;
use std::path::{Component, Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Mutex};
use std::time::{Duration, SystemTime};

use color_eyre::eyre::{Result, WrapErr, eyre};
use sha2::{Digest, Sha256};
use warpspec_cachefile::CacheDir;

use crate::generator::Generated;
use crate::zero_rustc::code_cache::{self, CodeCache, CodeEntry};

/// Environment variable configuring the total managed cache cap (bytes with optional K, M, G, T
/// suffix, `0`, or `unlimited`)
pub const ENV_MAX: &str = "WARPSPEC_CACHE_MAX";

/// Default total managed cache cap: 128 MiB
pub const DEFAULT_MAX: u64 = 128 << 20;

/// How old a `.partial-<pid>` or `.<pid>.tmp` file must be before a trim treats it
/// as abandoned by a dead process
pub const PARTIAL_AGE: Duration = Duration::from_secs(3600);

/// Configured size cap for a cache area or the whole managed cache
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CacheLimit {
    /// Keep managed entries at or below this many bytes (`0` evicts everything except protected
    /// and active entries; for `WARPSPEC_CODE_CACHE_MAX`, `0` disables `code/`)
    Bytes(u64),
    /// Do not auto-evict by total size (`unlimited`)
    Unlimited,
}

impl CacheLimit {
    /// The default unified cap: 128 MiB
    pub const DEFAULT: Self = Self::Bytes(DEFAULT_MAX);
}

/// Parsed cache size policy for a session, resolved once at the CLI boundary
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CachePolicy {
    /// Unified cap across all managed areas (`--cache-max` / `WARPSPEC_CACHE_MAX`)
    pub total: CacheLimit,
    /// Optional separate budget for `code/` (`WARPSPEC_CODE_CACHE_MAX`); `None` when unset
    pub code: Option<CacheLimit>,
}

impl CachePolicy {
    #[cfg(test)]
    pub const fn default_policy() -> Self {
        Self {
            total: CacheLimit::DEFAULT,
            code: None,
        }
    }

    /// Resolves the policy from an optional CLI `--cache-max` flag and the environment
    pub fn resolve(total_flag: Option<CacheLimit>) -> std::result::Result<Self, String> {
        Ok(Self {
            total: Self::resolve_total(total_flag)?,
            code: Self::resolve_code()?,
        })
    }

    /// Resolves the unified cap from an optional CLI flag, else `WARPSPEC_CACHE_MAX`, else
    /// [`CacheLimit::DEFAULT`]
    pub fn resolve_total(
        total_flag: Option<CacheLimit>,
    ) -> std::result::Result<CacheLimit, String> {
        if let Some(limit) = total_flag {
            return Ok(limit);
        }
        match read_env_limit(ENV_MAX)? {
            Some(limit) => Ok(limit),
            None => Ok(CacheLimit::DEFAULT),
        }
    }

    /// Resolves the optional `WARPSPEC_CODE_CACHE_MAX` sub-budget
    pub fn resolve_code() -> std::result::Result<Option<CacheLimit>, String> {
        read_env_limit(code_cache::ENV_MAX)
    }

    /// Effective byte budget for `code/` when bounded, `None` when unlimited
    pub fn effective_code_bytes(self) -> Option<u64> {
        match (self.total, self.code) {
            (_, Some(CacheLimit::Bytes(0))) => Some(0),
            (CacheLimit::Bytes(t), Some(CacheLimit::Bytes(c))) => Some(t.min(c)),
            (CacheLimit::Bytes(t), None | Some(CacheLimit::Unlimited)) => Some(t),
            (CacheLimit::Unlimited, Some(CacheLimit::Bytes(c))) => Some(c),
            (CacheLimit::Unlimited, None | Some(CacheLimit::Unlimited)) => None,
        }
    }
}

fn read_env_limit(name: &str) -> std::result::Result<Option<CacheLimit>, String> {
    let Some(raw) = std::env::var_os(name) else {
        return Ok(None);
    };
    let text = raw
        .to_str()
        .ok_or_else(|| format!("{name} is not valid UTF-8"))?;
    let trimmed = text.trim();
    if trimmed.is_empty() {
        return Ok(None);
    }
    parse_limit(trimmed)
        .map(Some)
        .map_err(|e| format!("{name}={text}: {e}"))
}

/// Parses a byte count such as `500000000`, `128M`, `2G` or `1TiB` (powers of 1024, with
/// optional `iB` or `B` suffix and optional `_` digit separators)
pub fn parse_bytes(s: &str) -> std::result::Result<u64, String> {
    let t = s.trim();
    let digits = t
        .find(|c: char| !c.is_ascii_digit() && c != '_')
        .unwrap_or(t.len());
    let (num, unit) = t.split_at(digits);
    let clean = num.replace('_', "");
    let n: u64 = clean
        .parse()
        .map_err(|_| format!("{s:?} is not a byte count such as 128M, 2G or 500000000"))?;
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

/// Parses a cache size limit: a byte count ([`parse_bytes`]) or `unlimited`
pub fn parse_limit(s: &str) -> std::result::Result<CacheLimit, String> {
    let t = s.trim();
    if t.eq_ignore_ascii_case("unlimited") {
        return Ok(CacheLimit::Unlimited);
    }
    parse_bytes(t)
        .map(CacheLimit::Bytes)
        .map_err(|_| format!("{s:?} is not a byte count (such as 128M, 2G, 0) or `unlimited`"))
}

/// Whether a session keeps what it builds in the managed cache areas
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CacheUse {
    /// Reuses and stores models, records and compiled code, and trims the cache to its cap when
    /// the session ends after writing to it
    Reuse,
    /// `--no-cache`: builds the model in scratch space; shared dependencies it installs (the
    /// bundled modules, runtime sources and runner build directory) stay cached, and the session
    /// never evicts anything
    Bypass,
}

/// What the end of a session does to the managed cache areas
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Trim {
    /// Never trims: a bypass session, an unlimited cap, or a cache this process does not hold
    Never,
    /// Trims nothing, as the session has written nothing yet
    Clean,
    /// Wrote to a managed area, so trims to the cap when the session ends
    Pending,
}

/// The cache root and the session one process holds on it
///
/// Every process that uses the cache, of any `warpspec` version, holds `cache.lock` shared,
/// and none of them takes a finer lock an older version would honor, so the only proof that no
/// other process is reading an entry is `cache.lock` held exclusively. Eviction therefore runs
/// at the end of a session that wrote to the cache, once all its clones are dropped: it trades
/// its shared hold for an exclusive one without waiting, and trims only when it gets it
#[derive(Clone, Debug)]
pub struct Cache {
    pub root: PathBuf,
    session: Arc<Session>,
}

#[derive(Debug)]
struct Session {
    root: PathBuf,
    policy: CachePolicy,
    /// The shared hold on `cache.lock`, None for a cache built for a test
    in_use: Option<File>,
    /// Canonical entry roots this session read or wrote, which its own trim keeps
    active: Mutex<BTreeSet<PathBuf>>,
    trim: Mutex<Trim>,
}

impl Drop for Session {
    fn drop(&mut self) {
        let trim = *self.trim.get_mut().unwrap_or_else(|p| p.into_inner());
        let (Trim::Pending, Some(lock), CacheLimit::Bytes(cap)) =
            (trim, &self.in_use, self.policy.total)
        else {
            return;
        };
        // a shared hold cannot become exclusive in place, so it is released first; any process
        // that takes the cache in between, a check or `cache clean`, makes the exclusive try
        // fail and the trim is left to a later session. Legacy locks (`build.lock`,
        // `runtime-*.lock`, `code/write.lock`) are also taken non-blocking so a concurrent older
        // `warpspec` release without `cache.lock` never has its build or runtime deleted under it
        if lock.unlock().is_err() || lock.try_lock().is_err() {
            return;
        }
        let Ok(Some(_legacy)) = try_acquire_legacy_locks(&self.root) else {
            return;
        };
        let active = std::mem::take(self.active.get_mut().unwrap_or_else(|p| p.into_inner()));
        evict::trim(&self.root, cap, &active);
    }
}

/// A cache file a lookup read without side effects, refreshed in the least recently used order
/// and protected only once the run that read it is selected ([`Cache::adopt`])
#[derive(Debug)]
pub struct CacheHit {
    path: PathBuf,
    file: File,
}

/// A generator digest known before the generator runs, and the memo it was read from
#[derive(Debug)]
pub struct KnownDigest {
    pub digest: String,
    /// The `digests/` memo, None where the platform hashes the executable instead (`MEMO`)
    pub memo: Option<CacheHit>,
}

impl Cache {
    /// `--cache-dir`, else `$WARPSPEC_CACHE_DIR`, `$XDG_CACHE_HOME/warpspec` or the platform's
    /// default (`default_root`), created when missing, with cache policy from the environment
    pub fn locate(flag: Option<&Path>) -> Result<Self> {
        Self::locate_with(flag, None, CacheUse::Reuse)
    }

    /// Like [`Self::locate`], applying an optional `--cache-max` override and `use_`
    pub fn locate_with(
        flag: Option<&Path>,
        max: Option<CacheLimit>,
        use_: CacheUse,
    ) -> Result<Self> {
        let policy = CachePolicy::resolve(max).map_err(|e| eyre!("{e}"))?;
        let root = Self::resolve(flag)?;
        std::fs::create_dir_all(&root)
            .wrap_err_with(|| format!("create cache directory {}", root.display()))?;
        let path = root.join(IN_USE_LOCK);
        let lock = open_lock_file(&path)?;
        lock.lock_shared()
            .wrap_err_with(|| format!("lock {}", path.display()))?;
        let trim = match (use_, policy.total) {
            (CacheUse::Bypass, _) | (_, CacheLimit::Unlimited) => Trim::Never,
            (CacheUse::Reuse, CacheLimit::Bytes(_)) => Trim::Clean,
        };
        Ok(Self::with_session(root, policy, Some(lock), trim))
    }

    fn with_session(root: PathBuf, policy: CachePolicy, in_use: Option<File>, trim: Trim) -> Self {
        Self {
            session: Arc::new(Session {
                root: root.clone(),
                policy,
                in_use,
                active: Mutex::new(BTreeSet::new()),
                trim: Mutex::new(trim),
            }),
            root,
        }
    }

    #[cfg(test)]
    pub fn for_test(root: PathBuf) -> Self {
        Self::with_session(root, CachePolicy::default_policy(), None, Trim::Never)
    }

    /// The cache's size policy
    pub fn policy(&self) -> CachePolicy {
        self.session.policy
    }

    /// Marks the cache entry containing `path` as used by this session, so its own trim keeps it
    pub fn protect(&self, path: &Path) {
        if let Some(root) = entry_root(&self.root, path) {
            self.session
                .active
                .lock()
                .unwrap_or_else(|p| p.into_inner())
                .insert(root);
        }
    }

    /// Records that this session wrote to a managed area, so it trims the cache to its cap when
    /// it ends; a no-op for a bypass session or an unlimited cap
    pub fn note_write(&self) {
        let mut trim = self.session.trim.lock().unwrap_or_else(|p| p.into_inner());
        if *trim == Trim::Clean {
            *trim = Trim::Pending;
        }
    }

    /// Refreshes and protects a file a side-effect-free lookup read, now that the run that read
    /// it is the one the check uses
    pub fn adopt(&self, hit: &CacheHit) {
        warpspec_cachefile::touch_if_stale(&hit.file);
        self.protect(&hit.path);
    }

    /// The Cranelift code cache of this session
    pub fn code_cache(&self) -> CodeCache {
        CodeCache::of_session(self.clone())
    }

    /// The absolute cache root `locate` uses, without creating it, for the commands that only
    /// inspect or empty the cache
    pub fn resolve(flag: Option<&Path>) -> Result<PathBuf> {
        let var = |name| std::env::var_os(name).filter(|v| !v.is_empty());
        let root = match flag {
            Some(dir) => dir.to_path_buf(),
            None => match var("WARPSPEC_CACHE_DIR") {
                Some(dir) => PathBuf::from(dir),
                None => match var("XDG_CACHE_HOME") {
                    Some(dir) => PathBuf::from(dir).join("warpspec"),
                    None => default_root()?,
                },
            },
        };
        std::path::absolute(&root)
            .wrap_err_with(|| format!("resolve cache directory {}", root.display()))
    }

    pub fn runtime_dir(&self, hash: &str) -> PathBuf {
        self.root.join(RUNTIME).join(hash)
    }

    pub fn bundled_dir(&self, hash: &str) -> PathBuf {
        self.root.join(BUNDLED).join(hash)
    }

    pub fn model_dir(&self, key: &str) -> PathBuf {
        self.root.join(MODELS).join(key)
    }

    /// Root-anchored directory handle for `models/<key>/`, for safe archive reads and writes
    #[cfg_attr(not(all(feature = "metal", target_os = "macos")), allow(dead_code))]
    pub fn model_cache_dir(&self, key: &str) -> CacheDir {
        CacheDir::under(&self.root, Path::new(MODELS).join(key))
    }

    /// Root-anchored directory handle for `ptx/` (kernels warpspec-ptx wrote)
    pub fn ptx_cache_dir(&self) -> CacheDir {
        CacheDir::under(&self.root, PTX)
    }

    /// Root-anchored directory handle for `cuda/` (kernels NVRTC compiled)
    pub fn cuda_cache_dir(&self) -> CacheDir {
        CacheDir::under(&self.root, CUDA)
    }

    /// Where a search spills states it cannot hold in memory
    pub fn spill_dir(&self) -> PathBuf {
        self.root.join(SPILL)
    }

    /// cuda-oxide's cargo target directory for `arch`
    pub fn oxide_target_dir(&self, arch: &str) -> PathBuf {
        self.root.join(OXIDE_TARGETS).join(arch)
    }

    /// The generation recorded for the generator inputs `key` (`generator::input_key`), read
    /// without side effects: [`Self::adopt`] refreshes the record once the run is selected
    pub fn recorded(&self, key: &str) -> Option<(Generated, CacheHit)> {
        let rel = Path::new(INPUTS).join(format!("{key}.json"));
        let mut file = warpspec_cachefile::open_regular_under(&self.root, &rel).ok()?;
        let mut text = Vec::new();
        file.read_to_end(&mut text).ok()?;
        let parsed: Generated = serde_json::from_slice(&text).ok()?;
        Some((
            parsed,
            CacheHit {
                path: self.root.join(rel),
                file,
            },
        ))
    }

    /// Records `generated` as what the generator wrote for the inputs `key`
    pub fn record(&self, key: &str, generated: &Generated) -> Result<()> {
        warpspec_cachefile::ensure_real_dir_under(&self.root, Path::new(INPUTS))
            .wrap_err_with(|| format!("create {}", self.root.join(INPUTS).display()))?;
        let path = self.inputs_file(key);
        write_atomic(&path, &serde_json::to_vec(generated)?)?;
        self.protect(&path);
        self.note_write();
        Ok(())
    }

    fn inputs_file(&self, key: &str) -> PathBuf {
        self.root.join(INPUTS).join(format!("{key}.json"))
    }

    /// Lowercase hex SHA-256 of the executable at `path` before the program runs, without side
    /// effects: remembered by an earlier digest of the file as it is now, which takes no reading
    /// of the file, or, where this platform remembers none (`MEMO`), hashed now, so a lookup
    /// keyed on it still finds what earlier checks recorded. [`Self::adopt`] refreshes the memo
    pub fn known_exe_digest(&self, path: &Path) -> Option<KnownDigest> {
        self.known_digest(path, MEMO)
    }

    fn known_digest(&self, path: &Path, memo: bool) -> Option<KnownDigest> {
        if !memo {
            return self.compute_digest(path, false).map(|d| KnownDigest {
                digest: d.digest,
                memo: None,
            });
        }
        let id = file_identity(path)?;
        let rel = Path::new(DIGESTS).join(&id[..32]);
        let mut file = warpspec_cachefile::open_regular_under(&self.root, &rel).ok()?;
        let mut text = String::new();
        file.read_to_string(&mut text).ok()?;
        let (who, digest) = text.split_once('\n')?;
        (who == id && digest.len() == 64).then(|| KnownDigest {
            digest: digest.to_string(),
            memo: Some(CacheHit {
                path: self.root.join(rel),
                file,
            }),
        })
    }

    /// Computes the executable's digest without writing to `digests/`, so a speculative run can
    /// return it in memory and publish only if selected
    pub fn compute_exe_digest(&self, path: &Path) -> Option<ComputedDigest> {
        self.compute_digest(path, MEMO)
    }

    fn compute_digest(&self, path: &Path, memo: bool) -> Option<ComputedDigest> {
        let id = memo.then(|| file_identity(path)).flatten();
        let bytes = std::fs::read(path).ok()?;
        if bytes.starts_with(b"#!") {
            return None;
        }
        let digest = hash_bytes(&bytes);
        // the file may have changed while it was read, so the memo is kept only when its
        // identity is still the one read before
        let memo_id = id.filter(|id| file_identity(path).as_deref() == Some(id.as_str()));
        Some(ComputedDigest { digest, memo_id })
    }

    /// Writes a previously computed digest memo to `digests/`, returning true when a file was
    /// written
    pub fn publish_exe_digest(&self, computed: &ComputedDigest) -> bool {
        let Some(id) = &computed.memo_id else {
            return false;
        };
        if warpspec_cachefile::ensure_real_dir_under(&self.root, Path::new(DIGESTS)).is_err() {
            return false;
        }
        let memo_path = self.digest_memo(id);
        if write_atomic(&memo_path, format!("{id}\n{}", computed.digest).as_bytes()).is_ok() {
            self.protect(&memo_path);
            self.note_write();
            true
        } else {
            false
        }
    }

    /// Lowercase hex SHA-256 of the executable at `path`, or `None` when it cannot be read or
    /// is a script (`#!`), whose bytes say nothing about the program it runs. Hashing a
    /// generator of several megabytes took longer than the rest of a warm check, so the digest
    /// is remembered under `digests/` by the file's identity (`file_identity`), which any write
    /// to the file changes
    #[cfg(test)]
    pub fn exe_digest(&self, path: &Path) -> Option<String> {
        self.digest(path, MEMO)
    }

    #[cfg(test)]
    fn digest(&self, path: &Path, memo: bool) -> Option<String> {
        if memo && let Some(known) = self.known_digest(path, true) {
            if let Some(hit) = &known.memo {
                self.adopt(hit);
            }
            return Some(known.digest);
        }
        let computed = self.compute_digest(path, memo)?;
        self.publish_exe_digest(&computed);
        Some(computed.digest)
    }

    fn digest_memo(&self, id: &str) -> PathBuf {
        self.root.join(DIGESTS).join(&id[..32])
    }

    /// The cargo target directory the runners built from runtime `hash` share. Another
    /// warpspec's runtime gets its own, so it never builds over this one's host library
    pub fn target_dir(&self, hash: &str) -> PathBuf {
        self.root.join(TARGETS).join(hash)
    }

    /// A fresh directory under `tmp/` for one invocation's scratch files, removed when the
    /// returned guard drops
    pub fn scratch(&self, tag: &str) -> Result<Scratch> {
        static SEQ: AtomicU64 = AtomicU64::new(0);
        let nanos = SystemTime::now()
            .duration_since(SystemTime::UNIX_EPOCH)
            .map(|d| d.as_nanos())
            .unwrap_or(0);
        let dir = self.root.join(TMP).join(format!(
            "{tag}-{}-{nanos}-{}",
            std::process::id(),
            SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        std::fs::create_dir_all(&dir).wrap_err_with(|| format!("create {}", dir.display()))?;
        Ok(Scratch(dir))
    }

    /// Holds the lock for runtime `hash` until dropped, serializing writes and stale-tree
    /// replacement for that runtime directory across processes and versions
    pub fn runtime_lock(&self, hash: &str) -> Result<File> {
        std::fs::create_dir_all(&self.root)
            .wrap_err_with(|| format!("create {}", self.root.display()))?;
        let path = self.root.join(runtime_lock_name(hash));
        let file = open_lock_file(&path)?;
        file.lock()
            .wrap_err_with(|| format!("lock {}", path.display()))?;
        Ok(file)
    }

    /// Holds the build lock until dropped. Runner builds share `targets/<hash>/`, and each copies
    /// the binary cargo writes at one fixed path out of it, so they take turns
    pub fn build_lock(&self, on_wait: impl FnOnce()) -> Result<File> {
        let path = self.root.join(BUILD_LOCK);
        let file = open_lock_file(&path)?;
        match file.try_lock() {
            Ok(()) => {}
            Err(std::fs::TryLockError::WouldBlock) => {
                on_wait();
                file.lock().wrap_err("wait for the build lock")?;
            }
            Err(std::fs::TryLockError::Error(e)) => {
                return Err(e).wrap_err_with(|| format!("lock {}", path.display()));
            }
        }
        Ok(file)
    }
}

/// Normalizes any path inside the cache to its top-level entry root (`<root>/<top>/<child>`)
pub fn entry_root(root: &Path, path: &Path) -> Option<PathBuf> {
    let rel = path.strip_prefix(root).ok()?;
    let mut comps = rel.components();
    let top = comps.next()?;
    let child = comps.next()?;
    match (top, child) {
        (Component::Normal(t), Component::Normal(c)) => Some(root.join(t).join(c)),
        _ => None,
    }
}

/// An executable's SHA-256 digest and its memo identity, computed without writing to the
/// cache so a speculative run can return it in memory and publish only if selected
#[derive(Clone, Debug)]
pub struct ComputedDigest {
    pub digest: String,
    memo_id: Option<String>,
}

/// Opens (creating) a lock file at `path`, refusing symlinks and non-regular files
fn open_lock_file(path: &Path) -> Result<File> {
    if let Ok(meta) = std::fs::symlink_metadata(path)
        && !meta.is_file()
    {
        return Err(eyre!("{} is not a regular file", path.display()));
    }
    File::options()
        .create(true)
        .truncate(false)
        .write(true)
        .open(path)
        .wrap_err_with(|| format!("open {}", path.display()))
}

pub fn runtime_lock_name(hash: &str) -> String {
    format!("{RUNTIME_LOCK_PREFIX}{hash}{LOCK_SUFFIX}")
}

pub const MODELS: &str = "models";
pub const CODE: &str = "code";
pub const INPUTS: &str = "inputs";
pub const TARGETS: &str = "targets";
pub const OXIDE_TARGETS: &str = "target-oxide";
/// The cargo target directory every runner shared before `targets/<hash>/`
pub const LEGACY_TARGET: &str = "target";
pub const RUNTIME: &str = "runtime";
pub const BUNDLED: &str = "bundled";
pub const PTX: &str = "ptx";
pub const CUDA: &str = "cuda";
pub const NVRTC: &str = "nvrtc";
pub const TMP: &str = "tmp";
pub const SPILL: &str = "spill";
pub const DIGESTS: &str = "digests";
pub const BUILD_LOCK: &str = "build.lock";
/// Every process that locates the cache holds this shared, and `warpspec cache clean`, `prune`
/// and the trim at the end of a session hold it exclusively, so they never delete what a
/// running check of any version is using
pub const IN_USE_LOCK: &str = "cache.lock";
/// The lock `nvrtc_install::lock` takes, inside `nvrtc/`
pub const NVRTC_INSTALL_LOCK: &str = "install.lock";
const RUNTIME_LOCK_PREFIX: &str = "runtime-";
/// The runtime locks, `runtime-<hash>.lock`, as reports name them together
pub const RUNTIME_LOCKS: &str = "runtime-*.lock";
pub(crate) const LOCK_SUFFIX: &str = ".lock";

/// Top-level directories owned by managed (auto-evicted) cache areas
pub const MANAGED_TOP_DIRS: &[&str] = &[
    MODELS,
    INPUTS,
    CODE,
    TARGETS,
    OXIDE_TARGETS,
    LEGACY_TARGET,
    RUNTIME,
    BUNDLED,
    PTX,
    CUDA,
    DIGESTS,
];

/// Every top-level directory the cache writes, by the area it belongs to
const LAYOUT: &[(&str, Area)] = &[
    (MODELS, Area::Models),
    (INPUTS, Area::Models),
    (CODE, Area::Code),
    (TARGETS, Area::Build),
    (OXIDE_TARGETS, Area::Build),
    (LEGACY_TARGET, Area::Build),
    (RUNTIME, Area::Runtime),
    (BUNDLED, Area::Runtime),
    (PTX, Area::Kernels),
    (CUDA, Area::Kernels),
    (DIGESTS, Area::Digests),
    (NVRTC, Area::Nvrtc),
    (TMP, Area::Scratch),
    (SPILL, Area::Scratch),
];

/// What an entry of the cache holds
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, serde::Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Area {
    /// Generated models with their compiled runners, Metal archives and lowerings, and the
    /// generator records that point at them
    Models,
    /// Native code Cranelift compiled for models, `.wscode` files
    Code,
    /// Cargo build directories for rustc-built runners and cuda-oxide kernels
    Build,
    /// The embedded host sources and the generator's bundled modules
    Runtime,
    /// GPU kernels compiled as PTX or with NVRTC
    Kernels,
    /// Remembered SHA-256 digests of generator executables
    Digests,
    /// NVRTC downloaded from NVIDIA (never auto-evicted or pruned)
    Nvrtc,
    /// Active per-run scratch space and spilled search states (never auto-evicted or pruned)
    Scratch,
    /// The lock files concurrent processes coordinate through, which nothing deletes
    Locks,
    /// Anything warpspec does not write, which nothing deletes
    Other,
}

impl Area {
    pub const ALL: [Self; 10] = [
        Self::Models,
        Self::Code,
        Self::Build,
        Self::Runtime,
        Self::Kernels,
        Self::Digests,
        Self::Nvrtc,
        Self::Scratch,
        Self::Locks,
        Self::Other,
    ];

    /// Whether this area counts toward the unified cache cap and is subject to the trim after a
    /// check and `warpspec cache prune`
    pub fn is_managed(self) -> bool {
        matches!(
            self,
            Self::Models | Self::Code | Self::Build | Self::Runtime | Self::Kernels | Self::Digests
        )
    }

    /// The area whose top-level directory is `name`, if any
    pub fn of_dir(name: &str) -> Option<Self> {
        LAYOUT.iter().find(|(n, _)| *n == name).map(|(_, a)| *a)
    }

    /// The area of `name`, a top-level file: a lock, or something warpspec does not write
    pub fn of_file(name: &str) -> Self {
        let runtime_lock = name
            .strip_prefix(RUNTIME_LOCK_PREFIX)
            .and_then(|n| n.strip_suffix(LOCK_SUFFIX))
            .is_some_and(|h| is_hex(h, 16));
        if name == BUILD_LOCK || name == IN_USE_LOCK || runtime_lock {
            Self::Locks
        } else {
            Self::Other
        }
    }

    /// The top-level directories this area owns
    pub fn dirs(self) -> impl Iterator<Item = &'static str> {
        LAYOUT
            .iter()
            .filter(move |(_, a)| *a == self)
            .map(|(n, _)| *n)
    }

    pub fn name(self) -> &'static str {
        match self {
            Self::Models => "models",
            Self::Code => "code",
            Self::Build => "build",
            Self::Runtime => "runtime",
            Self::Kernels => "kernels",
            Self::Digests => "digests",
            Self::Nvrtc => "nvrtc",
            Self::Scratch => "scratch",
            Self::Locks => "locks",
            Self::Other => "other",
        }
    }
}

/// Non-following file kind of a directory entry, excluding symlinks and special files
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FileKind {
    File,
    Dir,
    /// Symlink, FIFO, socket, or device node — never owned or deleted by warpspec
    Special,
}

impl FileKind {
    pub fn of(ft: std::fs::FileType) -> Self {
        if ft.is_symlink() {
            Self::Special
        } else if ft.is_dir() {
            Self::Dir
        } else if ft.is_file() {
            Self::File
        } else {
            Self::Special
        }
    }
}

/// Active version tags for the currently running `warpspec` binary
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ActiveVersions {
    /// Embedded runtime/bundled/target hash (`runtime::hash()`)
    pub runtime_hash: &'static str,
    /// Active Cranelift `.wscode` build tag, `None` when Cranelift has no host target
    pub code_build: Option<&'static str>,
}

impl ActiveVersions {
    pub fn current() -> Self {
        Self {
            runtime_hash: crate::runtime::hash(),
            code_build: code_cache::current_build_tag(),
        }
    }
}

/// How auto-eviction and `warpspec cache prune` treat an entry
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Retention {
    /// Never evicted or pruned (`nvrtc/`, `tmp/`, `spill/`, locks, foreign files, live partials)
    NeverEvict,
    /// Belongs to an older binary/ABI version or an abandoned dead writer; evicted first
    StaleVersion,
    /// Active version's shared `runtime/<hash>/` or `bundled/<hash>/`; counted in managed size
    /// and kept while this version runs
    ActiveVersion,
    /// Regular managed entry evicted least recently used first once total exceeds the cap
    Lru,
}

impl Retention {
    /// Whether `warpspec cache prune` may remove this entry
    pub fn is_prunable(self) -> bool {
        matches!(self, Self::StaleVersion | Self::Lru)
    }
}

/// The area of `name`, a child of the top-level directory `top` at `path`: `top`'s own only
/// when its name, file kind and directory contents (where it is a tree) are provably ones
/// warpspec writes there, `Locks` for a lock, and `Other` for anything else (including symlinks,
/// special files, or a directory holding any foreign file, symlink or `.tla` module), so `clean`,
/// `prune` and auto-eviction never delete anything warpspec did not write
pub fn child_area(top: &str, name: &str, kind: FileKind, path: &Path) -> Area {
    if kind == FileKind::Special {
        return Area::Other;
    }
    let Some(area) = Area::of_dir(top) else {
        return Area::Other;
    };
    let is_dir = kind == FileKind::Dir;
    let is_file = kind == FileKind::File;
    let ours = match top {
        MODELS => is_dir && is_model_key(name) && is_model_dir(path),
        INPUTS => is_file && is_inputs_file(name),
        DIGESTS => {
            let (base, _) = split_partial(name);
            is_file && is_hex(base, 32)
        }
        CODE if is_file && name == code_cache::LOCK => return Area::Locks,
        CODE => is_file && code_cache::is_cache_file(name),
        TARGETS => is_dir && is_hex(name, 16) && is_cargo_host_target(path),
        RUNTIME => is_dir && is_hex(name, 16) && is_runtime_tree(name, path),
        BUNDLED => is_dir && is_hex(name, 16) && is_bundled_tree(name, path),
        OXIDE_TARGETS => {
            is_dir && name.strip_prefix("sm_").is_some_and(is_digits) && is_oxide_target(path)
        }
        // legacy `target/` is classified atomically as one tree by `is_legacy_target`, never
        // child-by-child, so its marker cannot be separated from its build artifacts
        LEGACY_TARGET => false,
        PTX | CUDA => is_file && is_kernel_file(name),
        NVRTC if is_file && name == NVRTC_INSTALL_LOCK => return Area::Locks,
        NVRTC => is_dir && is_nvrtc_dir(name) && is_nvrtc_tree(path),
        TMP => is_dir && is_scratch_dir(name) && is_scratch_tree(path),
        SPILL => is_dir && is_spill_dir(name) && holds_no_module(path),
        _ => false,
    };
    if ours { area } else { Area::Other }
}

/// Retention classification for an already-verified managed entry at `path`, along with whether
/// the entry belongs to another `warpspec` version modified within [`PARTIAL_AGE`] (indicating a
/// concurrent older binary without `cache.lock` may be active)
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RetentionInfo {
    pub retention: Retention,
    pub other_version_recent: bool,
}

/// Classifies the retention of a verified managed entry (`top`/`name` at `path`) given its
/// measured `modified` time (newest file in the entry)
pub fn classify_retention(
    top: &str,
    name: &str,
    path: &Path,
    modified: Option<SystemTime>,
    now: SystemTime,
    versions: &ActiveVersions,
) -> RetentionInfo {
    let past_grace =
        modified.is_some_and(|t| now.duration_since(t).is_ok_and(|age| age > PARTIAL_AGE));
    let stale_partial = || RetentionInfo {
        retention: if past_grace {
            Retention::StaleVersion
        } else {
            Retention::NeverEvict
        },
        other_version_recent: false,
    };
    let other_version = || RetentionInfo {
        retention: if past_grace {
            Retention::StaleVersion
        } else {
            Retention::NeverEvict
        },
        other_version_recent: !past_grace,
    };
    match top {
        INPUTS | DIGESTS if split_partial(name).1 => stale_partial(),
        PTX | CUDA if is_kernel_tmp(name) => stale_partial(),
        CODE => match code_cache::classify_entry(name, versions.code_build) {
            Some(CodeEntry::Partial) => stale_partial(),
            Some(CodeEntry::StaleBuild) => other_version(),
            Some(CodeEntry::Current) => RetentionInfo {
                retention: Retention::Lru,
                other_version_recent: false,
            },
            None => RetentionInfo {
                retention: Retention::NeverEvict,
                other_version_recent: false,
            },
        },
        RUNTIME | BUNDLED => {
            if name == versions.runtime_hash {
                RetentionInfo {
                    retention: Retention::ActiveVersion,
                    other_version_recent: false,
                }
            } else {
                other_version()
            }
        }
        TARGETS => {
            if name == versions.runtime_hash {
                RetentionInfo {
                    retention: Retention::Lru,
                    other_version_recent: false,
                }
            } else {
                other_version()
            }
        }
        LEGACY_TARGET => other_version(),
        MODELS if model_has_live_partial(path, now) => RetentionInfo {
            retention: Retention::NeverEvict,
            other_version_recent: false,
        },
        _ => RetentionInfo {
            retention: Retention::Lru,
            other_version_recent: false,
        },
    }
}

/// Whether `target_dir` (`<root>/target`) is provably, as a whole, the shared cargo target
/// directory runners were built in before `targets/<hash>/`: everything in it has the place and
/// shape cargo gives a release build of warpspec's `tla-gpu-host`, and one of its artifacts is
/// there. Eviction, `cache prune` and `cache clean --target` remove the tree as one unit, so
/// anything else in it makes the whole tree foreign (`Area::Other`) and kept:
///
/// - a `Cargo.toml` beside it (a Rust project's own `target/`), or no `CACHEDIR.TAG`
/// - a symlink or special file anywhere in the tree
/// - a top-level, target-triple or profile child cargo does not write there, such as `debug/`,
///   a user's file, or a module (`Limits.tla`) a check could load with `--lib`
/// - a non-empty `tmp/`, or a file or directory under `deps/`, `build/`, `.fingerprint/`,
///   `incremental/` or `examples/` that is not named like a crate's build output
/// - a TLA+ module (`.tla`) at any depth
pub fn is_legacy_target(root: &Path, target_dir: &Path) -> bool {
    if !matches!(
        std::fs::symlink_metadata(root.join("Cargo.toml")),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound
    ) {
        return false;
    }
    is_cargo_host_target(target_dir)
}

/// Whether `target_dir` is provably a cargo target directory for warpspec's `tla-gpu-host`
/// release build, with no foreign files, symlinks, special files or `.tla` modules at any depth
fn is_cargo_host_target(target_dir: &Path) -> bool {
    if !std::fs::symlink_metadata(target_dir.join("CACHEDIR.TAG")).is_ok_and(|m| m.is_file()) {
        return false;
    }
    let mut host = false;
    let owned = each_child(target_dir, |kind, name, path| match (kind, name) {
        (FileKind::File, "CACHEDIR.TAG" | ".rustc_info.json") => true,
        (FileKind::File, lock) if is_cargo_lock(lock) => true,
        (FileKind::Dir, "tmp") => is_empty_dir(path),
        (FileKind::Dir, "release") => is_host_profile(path, &mut host),
        (FileKind::Dir, triple) if is_target_triple(triple) => {
            let mut release = false;
            each_child(path, |kind, name, path| match (kind, name) {
                (FileKind::File, lock) if is_cargo_lock(lock) => true,
                (FileKind::Dir, "release") => {
                    release = true;
                    is_host_profile(path, &mut host)
                }
                _ => false,
            }) && release
        }
        _ => false,
    });
    owned && host
}

/// Whether `target_dir` is provably a `cargo oxide build` target directory for warpspec's
/// `tla-gpu-kernels` crate, with no foreign files, symlinks, special files or `.tla` modules
fn is_oxide_target(target_dir: &Path) -> bool {
    if !std::fs::symlink_metadata(target_dir.join("CACHEDIR.TAG")).is_ok_and(|m| m.is_file()) {
        return false;
    }
    let mut kernels = false;
    let owned = each_child(target_dir, |kind, name, path| match (kind, name) {
        (FileKind::File, "CACHEDIR.TAG" | ".rustc_info.json") => true,
        (FileKind::File, lock) if is_cargo_lock(lock) => true,
        (FileKind::Dir, "tmp") => is_empty_dir(path),
        (FileKind::Dir, "release") => is_oxide_profile(path, &mut kernels),
        (FileKind::Dir, triple) if is_target_triple(triple) => {
            let mut release = false;
            each_child(path, |kind, name, path| match (kind, name) {
                (FileKind::File, lock) if is_cargo_lock(lock) => true,
                (FileKind::Dir, "release") => {
                    release = true;
                    is_oxide_profile(path, &mut kernels)
                }
                _ => false,
            }) && release
        }
        _ => false,
    });
    owned && kernels
}

/// Calls `owned` on each child of `dir` with its non-following kind, name and path, and whether
/// all of them are owned; false for a child that is not UTF-8 or cannot be read, and for a
/// symlink or special file, which nothing owns
fn each_child(dir: &Path, mut owned: impl FnMut(FileKind, &str, &Path) -> bool) -> bool {
    let Ok(entries) = std::fs::read_dir(dir) else {
        return false;
    };
    for item in entries {
        let Ok(item) = item else {
            return false;
        };
        let Ok(ft) = item.file_type() else {
            return false;
        };
        let kind = FileKind::of(ft);
        let name = item.file_name();
        let Some(name) = name.to_str() else {
            return false;
        };
        if kind == FileKind::Special || !owned(kind, name, &item.path()) {
            return false;
        }
    }
    true
}

/// A release profile directory of a `tla-gpu-host` build: cargo's lock files, the host's own
/// artifacts, and cargo's per-crate directories, noting in `host` when a host artifact is there
fn is_host_profile(release: &Path, host: &mut bool) -> bool {
    each_child(release, |kind, name, path| match (kind, name) {
        (FileKind::File, lock) if is_cargo_lock(lock) => true,
        (FileKind::File, artifact) if is_host_artifact(artifact) => {
            *host = true;
            true
        }
        (FileKind::Dir, ".fingerprint" | "build" | "incremental") => {
            each_child(path, |kind, name, path| {
                if kind == FileKind::Dir && is_host_crate_dir(name) {
                    *host = true;
                }
                kind == FileKind::Dir && is_crate_output(name) && holds_no_module(path)
            })
        }
        (FileKind::Dir, "deps" | "examples") => each_child(path, |kind, name, _| {
            if kind == FileKind::File && is_host_dep_artifact(name) {
                *host = true;
            }
            kind == FileKind::File && is_crate_artifact(name)
        }),
        _ => false,
    })
}

/// A release profile directory of a `tla-gpu-kernels` `cargo oxide` build
fn is_oxide_profile(release: &Path, kernels: &mut bool) -> bool {
    each_child(release, |kind, name, path| match (kind, name) {
        (FileKind::File, lock) if is_cargo_lock(lock) => true,
        (FileKind::File, artifact) if is_oxide_artifact(artifact) => {
            *kernels = true;
            true
        }
        (FileKind::Dir, ".fingerprint" | "build" | "incremental") => {
            each_child(path, |kind, name, path| {
                if kind == FileKind::Dir && is_oxide_crate_dir(name) {
                    *kernels = true;
                }
                kind == FileKind::Dir && is_crate_output(name) && holds_no_module(path)
            })
        }
        (FileKind::Dir, "deps" | "examples") => each_child(path, |kind, name, _| {
            if kind == FileKind::File && is_oxide_dep_artifact(name) {
                *kernels = true;
            }
            kind == FileKind::File && is_oxide_crate_artifact(name)
        }),
        _ => false,
    })
}

fn is_host_crate_dir(name: &str) -> bool {
    name == "tla-gpu-host"
        || (name.starts_with("tla-gpu-host-") && name != "tla-gpu-host-")
        || (name.starts_with("tla_gpu_host-") && name != "tla_gpu_host-")
}

fn is_host_dep_artifact(name: &str) -> bool {
    name.starts_with("libtla_gpu_host")
        || name.starts_with("tla_gpu_host")
        || name.starts_with("tla-gpu-host")
}

fn is_oxide_crate_dir(name: &str) -> bool {
    name == "tla-gpu-kernels"
        || (name.starts_with("tla-gpu-kernels-") && name != "tla-gpu-kernels-")
        || (name.starts_with("tla_gpu_kernels-") && name != "tla_gpu_kernels-")
}

fn is_oxide_dep_artifact(name: &str) -> bool {
    name.starts_with("libtla_gpu_kernels")
        || name.starts_with("tla_gpu_kernels")
        || name.starts_with("tla-gpu-kernels")
}

/// The release artifacts cargo uplifts for `tla-gpu-kernels` under `cargo oxide build`
fn is_oxide_artifact(name: &str) -> bool {
    matches!(
        name,
        "libtla_gpu_kernels.rlib"
            | "libtla_gpu_kernels.d"
            | "libtla_gpu_kernels.a"
            | "tla_gpu_kernels.ptx"
            | "tla_gpu_kernels.bc"
            | "tla_gpu_kernels.ll"
            | "tla-gpu-kernels.d"
    )
}

fn is_oxide_crate_artifact(name: &str) -> bool {
    is_crate_artifact(name)
        || name
            .split_once('.')
            .is_some_and(|(stem, ext)| is_crate_output(stem) && matches!(ext, "bc" | "ll" | "ptx"))
}

/// The release artifacts cargo uplifts for `tla-gpu-host`: its binary, library and dep-info
fn is_host_artifact(name: &str) -> bool {
    matches!(
        name,
        "tla-gpu-host"
            | "tla-gpu-host.exe"
            | "tla-gpu-host.d"
            | "tla-gpu-host.pdb"
            | "tla_gpu_host.pdb"
            | "libtla_gpu_host.rlib"
            | "libtla_gpu_host.d"
    )
}

/// The lock files cargo keeps in a target or profile directory
fn is_cargo_lock(name: &str) -> bool {
    matches!(
        name,
        ".cargo-lock" | ".cargo-artifact-lock" | ".cargo-build-lock"
    )
}

/// A per-crate directory name cargo writes, such as `serde-1a2b3c4d5e6f7a8b` or `serde`
fn is_crate_output(name: &str) -> bool {
    !name.is_empty()
        && name
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b == b'_' || b == b'-')
}

/// A compiled crate file cargo writes under `deps/` or `examples/`, such as
/// `libserde-1a2b3c4d5e6f7a8b.rlib`, or an executable with no extension
fn is_crate_artifact(name: &str) -> bool {
    let (stem, ext) = name.split_once('.').unwrap_or((name, ""));
    is_crate_output(stem)
        && (ext.is_empty()
            || matches!(
                ext,
                "rlib"
                    | "rmeta"
                    | "d"
                    | "so"
                    | "dylib"
                    | "dll"
                    | "lib"
                    | "pdb"
                    | "exp"
                    | "a"
                    | "o"
                    | "exe"
                    | "dwp"
                    | "dll.lib"
                    | "dll.exp"
            ))
}

/// Whether the tree at `dir` holds only real directories and regular files, none a TLA+ module
fn holds_no_module(dir: &Path) -> bool {
    each_child(dir, |kind, name, path| match kind {
        FileKind::Dir => holds_no_module(path),
        _ => !name
            .rsplit_once('.')
            .is_some_and(|(_, ext)| ext.eq_ignore_ascii_case("tla")),
    })
}

/// Whether `dir` is a real directory with nothing in it
fn is_empty_dir(dir: &Path) -> bool {
    std::fs::read_dir(dir).is_ok_and(|mut entries| entries.next().is_none())
}

/// Reads `.complete` directly under `dir` (never following a symlink) and checks that it equals
/// `expected_hash`
fn has_complete_marker(dir: &Path, expected_hash: &str) -> bool {
    let Ok(mut file) = warpspec_cachefile::open_regular_under(dir, Path::new(".complete")) else {
        return false;
    };
    let Ok(meta) = file.metadata() else {
        return false;
    };
    if meta.len() > 64 {
        return false;
    }
    let mut text = String::new();
    file.read_to_string(&mut text).is_ok() && text.trim() == expected_hash
}

/// Whether `dir` holds only real directories and `.rs` regular files
fn only_rs_files(dir: &Path) -> bool {
    each_child(dir, |kind, name, path| match kind {
        FileKind::Dir => only_rs_files(path),
        FileKind::File => name.ends_with(".rs"),
        FileKind::Special => false,
    })
}

/// Whether `dir` is `gen/` holding only `modules/` with warpspec's known bundled `.tla` modules
fn is_bundled_gen_dir(dir: &Path, require_module: bool) -> bool {
    let mut has_module = false;
    let ok = each_child(dir, |kind, name, path| {
        kind == FileKind::Dir
            && name == "modules"
            && each_child(path, |kind, name, _| {
                if kind == FileKind::File && crate::runtime::is_bundled_module(name) {
                    has_module = true;
                    true
                } else {
                    false
                }
            })
    });
    ok && (!require_module || has_module)
}

/// Whether `dir` is provably a `runtime/<hash>/` embedded source tree warpspec wrote
fn is_runtime_tree(hash: &str, dir: &Path) -> bool {
    if !has_complete_marker(dir, hash) {
        return false;
    }
    let mut has_host_manifest = false;
    let owned = each_child(dir, |kind, name, path| match (kind, name) {
        (FileKind::File, ".complete") => true,
        (FileKind::Dir, "host") => each_child(path, |kind, name, path| match (kind, name) {
            (FileKind::File, "Cargo.toml") => {
                has_host_manifest = true;
                true
            }
            (FileKind::File, "Cargo.lock") => true,
            (FileKind::Dir, "src") => only_rs_files(path),
            _ => false,
        }),
        (FileKind::Dir, "intern") => each_child(path, |kind, name, path| match (kind, name) {
            (FileKind::File, "Cargo.toml") => true,
            (FileKind::Dir, "benches" | "src") => only_rs_files(path),
            _ => false,
        }),
        (FileKind::Dir, "model") => only_rs_files(path),
        (FileKind::Dir, "gen") => is_bundled_gen_dir(path, false),
        _ => false,
    });
    owned && has_host_manifest
}

/// Whether `dir` is provably a `bundled/<hash>/` module tree warpspec wrote
fn is_bundled_tree(hash: &str, dir: &Path) -> bool {
    if !has_complete_marker(dir, hash) {
        return false;
    }
    let mut has_gen = false;
    let owned = each_child(dir, |kind, name, path| match (kind, name) {
        (FileKind::File, ".complete") => true,
        (FileKind::Dir, "gen") => {
            has_gen = true;
            is_bundled_gen_dir(path, true)
        }
        _ => false,
    });
    owned && has_gen
}

/// Whether `dir` is provably a `models/<key>/` directory warpspec wrote, with no foreign files,
/// symlinks, special files or `.tla` modules at any depth
fn is_model_dir(dir: &Path) -> bool {
    let mut has_any = false;
    let owned = each_child(dir, |kind, name, path| match (kind, name) {
        (
            FileKind::File,
            "model.rs" | "source.txt" | "models.rs" | "runner" | "runner.exe" | "runner.pdb",
        ) => {
            has_any = true;
            true
        }
        (FileKind::File, f) if is_model_partial_file(f) || is_metal_archive_file(f) => {
            has_any = true;
            true
        }
        (FileKind::Dir, "zero") => {
            has_any = true;
            is_zero_dir(path)
        }
        (FileKind::Dir, "gpu-src") => {
            has_any = true;
            is_gpu_src_tree(path)
        }
        (FileKind::Dir, "ptx-out") => {
            has_any = true;
            each_child(path, |kind, name, _| {
                kind == FileKind::File && name.ends_with(".ptx")
            })
        }
        _ => false,
    });
    owned && has_any
}

fn is_model_partial_file(name: &str) -> bool {
    let (base, is_partial) = split_partial(name);
    is_partial
        && matches!(
            base,
            "model" | "model.rs" | "source" | "source.txt" | "runner" | "runner.exe"
        )
}

/// `<16 hex>-<24 hex>.metalarchive` or `<16 hex>-<24 hex>.metalarchive.partial-<pid>-<seq>`
fn is_metal_archive_file(name: &str) -> bool {
    let base = match name.split_once(".partial-") {
        Some((b, tail)) => match tail.split_once('-') {
            Some((pid, seq)) if is_digits(pid) && is_digits(seq) => b,
            _ => return false,
        },
        None => name,
    };
    base.strip_suffix(".metalarchive")
        .and_then(|s| s.split_once('-'))
        .is_some_and(|(env, prog)| is_hex(env, 16) && is_hex(prog, 24))
}

fn is_zero_dir(dir: &Path) -> bool {
    each_child(dir, |kind, name, path| {
        kind == FileKind::Dir
            && !name.is_empty()
            && name.len() <= 64
            && name
                .bytes()
                .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
            && each_child(path, |kind, name, _| {
                kind == FileKind::File && is_zero_file(name)
            })
    })
}

fn is_zero_file(name: &str) -> bool {
    let (base, is_partial) = split_partial(name);
    if is_partial {
        return matches!(base, "model" | "model.lir" | "model.json" | "model.c");
    }
    matches!(
        name,
        "model.lir"
            | "model.json"
            | "model.c"
            | "model.so"
            | "model.dylib"
            | "model.dll"
            | "model.lib"
            | "model.exp"
            | "model.pdb"
            | "model.o"
            | "model.obj"
    )
}

/// `models/<key>/gpu-src/` written by `gpu_build::tree`
fn is_gpu_src_tree(dir: &Path) -> bool {
    each_child(dir, |kind, name, path| match (kind, name) {
        (FileKind::Dir, "host") => each_child(path, |kind, name, path| match (kind, name) {
            (FileKind::File, "Cargo.toml" | "Cargo.lock") => true,
            (FileKind::Dir, "src") => only_rs_files(path),
            _ => false,
        }),
        (FileKind::Dir, "intern") => each_child(path, |kind, name, path| match (kind, name) {
            (FileKind::File, "Cargo.toml") => true,
            (FileKind::Dir, "benches" | "src") => only_rs_files(path),
            _ => false,
        }),
        (FileKind::Dir, "model") => only_rs_files(path),
        (FileKind::Dir, "kernels") => each_child(path, |kind, name, path| match (kind, name) {
            (FileKind::File, "Cargo.toml" | "Cargo.lock" | "rust-toolchain.toml") => true,
            (FileKind::Dir, "src") => only_rs_files(path),
            (FileKind::Dir, "ptx") => each_child(path, |kind, name, _| {
                kind == FileKind::File && name.ends_with(".ptx")
            }),
            _ => false,
        }),
        (FileKind::Dir, "gen") => is_bundled_gen_dir(path, false),
        _ => false,
    })
}

/// Whether a verified `models/<key>/` directory holds an active partial file modified within
/// [`PARTIAL_AGE`]
fn model_has_live_partial(dir: &Path, now: SystemTime) -> bool {
    let is_live = |p: &Path| {
        std::fs::symlink_metadata(p)
            .and_then(|m| m.modified())
            .ok()
            .is_none_or(|t| !now.duration_since(t).is_ok_and(|age| age > PARTIAL_AGE))
    };
    let Ok(entries) = std::fs::read_dir(dir) else {
        return false;
    };
    for item in entries.flatten() {
        let name = item.file_name().to_string_lossy().into_owned();
        if (is_model_partial_file(&name)
            || (is_metal_archive_file(&name) && name.contains(".partial-")))
            && is_live(&item.path())
        {
            return true;
        }
        if name == "zero"
            && let Ok(lowers) = std::fs::read_dir(item.path())
        {
            for lower in lowers.flatten() {
                if let Ok(files) = std::fs::read_dir(lower.path()) {
                    for f in files.flatten() {
                        let fname = f.file_name().to_string_lossy().into_owned();
                        if split_partial(&fname).1 && is_live(&f.path()) {
                            return true;
                        }
                    }
                }
            }
        }
    }
    false
}

/// Whether `name` is an `inputs/` cache file (`<64-hex>.json`, or its partial write)
fn is_inputs_file(name: &str) -> bool {
    let (base, is_partial) = split_partial(name);
    if is_partial {
        is_hex(base, 64) || base.strip_suffix(".json").is_some_and(|k| is_hex(k, 64))
    } else {
        name.strip_suffix(".json").is_some_and(|k| is_hex(k, 64))
    }
}

/// Whether `dir` is a `tmp/<scratch>` tree with no symlinks, special files or foreign `.tla`
/// modules (bundled modules staged under `gen/modules/` are allowed)
fn is_scratch_tree(dir: &Path) -> bool {
    scratch_tree_ok(dir, None, None)
}

fn scratch_tree_ok(dir: &Path, parent_name: Option<&str>, grandparent_name: Option<&str>) -> bool {
    each_child(dir, |kind, name, path| match kind {
        FileKind::Dir => scratch_tree_ok(path, Some(name), parent_name),
        FileKind::File => {
            let is_tla = name
                .rsplit_once('.')
                .is_some_and(|(_, ext)| ext.eq_ignore_ascii_case("tla"));
            !is_tla
                || (parent_name == Some("modules")
                    && grandparent_name == Some("gen")
                    && crate::runtime::is_bundled_module(name))
        }
        FileKind::Special => false,
    })
}

/// Whether `dir` is an `nvrtc/<install>` tree with no `.tla` modules, no special files, and no
/// symlinks pointing outside `dir` (NVIDIA's Linux archives contain internal relative SONAME
/// symlinks such as `libnvrtc.so -> libnvrtc.so.12`)
fn is_nvrtc_tree(dir: &Path) -> bool {
    nvrtc_tree_ok(dir, 0)
}

fn nvrtc_tree_ok(dir: &Path, depth: usize) -> bool {
    let Ok(entries) = std::fs::read_dir(dir) else {
        return false;
    };
    for item in entries {
        let Ok(item) = item else {
            return false;
        };
        let Ok(ft) = item.file_type() else {
            return false;
        };
        let name = item.file_name();
        let Some(name) = name.to_str() else {
            return false;
        };
        if ft.is_symlink() {
            let Ok(target) = std::fs::read_link(item.path()) else {
                return false;
            };
            if !relative_symlink_stays_within(&target, depth) {
                return false;
            }
            continue;
        }
        if ft.is_dir() {
            if !nvrtc_tree_ok(&item.path(), depth + 1) {
                return false;
            }
            continue;
        }
        if !ft.is_file() {
            return false;
        }
        if name
            .rsplit_once('.')
            .is_some_and(|(_, ext)| ext.eq_ignore_ascii_case("tla"))
        {
            return false;
        }
    }
    true
}

fn relative_symlink_stays_within(target: &Path, depth: usize) -> bool {
    if target.is_absolute() {
        return false;
    }
    let mut level = depth as isize;
    for comp in target.components() {
        match comp {
            Component::CurDir => {}
            Component::ParentDir => {
                level -= 1;
                if level < 0 {
                    return false;
                }
            }
            Component::Normal(_) => level += 1,
            Component::Prefix(_) | Component::RootDir => return false,
        }
    }
    true
}

fn is_spill_dir(name: &str) -> bool {
    name.strip_prefix("warpspec-spill-")
        .and_then(|r| r.split_once('-'))
        .is_some_and(|(pid, nanos)| is_digits(pid) && is_digits(nanos))
}

fn is_target_triple(name: &str) -> bool {
    name.contains('-')
        && !name.starts_with('-')
        && !name.ends_with('-')
        && name
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b == b'-' || b == b'_')
}

/// Splits `<base>.partial-<pid>` into `(base, true)`, or `(name, false)` otherwise
fn split_partial(name: &str) -> (&str, bool) {
    match name.split_once(".partial-") {
        Some((base, pid)) if is_digits(pid) => (base, true),
        _ => (name, false),
    }
}

/// Whether `name` is a model key, the name of a `models/<key>/` directory
pub(crate) fn is_model_key(name: &str) -> bool {
    is_hex(name, 20)
}

fn is_hex(s: &str, len: usize) -> bool {
    s.len() == len
        && s.bytes()
            .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
}

fn is_digits(s: &str) -> bool {
    !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit())
}

/// `<key>.ptx` or `<key>.cubin`, or one being written, `<key>.<ext>.<pid>.tmp`
fn is_kernel_file(name: &str) -> bool {
    let Some((key, rest)) = name.split_once('.') else {
        return false;
    };
    let ext_ok = |e: &str| e == "ptx" || e == "cubin";
    is_hex(key, 20)
        && match rest.split_once('.') {
            None => ext_ok(rest),
            Some((ext, tail)) => ext_ok(ext) && tail.strip_suffix(".tmp").is_some_and(is_digits),
        }
}

fn is_kernel_tmp(name: &str) -> bool {
    let Some((key, rest)) = name.split_once('.') else {
        return false;
    };
    is_hex(key, 20)
        && rest.split_once('.').is_some_and(|(ext, tail)| {
            (ext == "ptx" || ext == "cubin") && tail.strip_suffix(".tmp").is_some_and(is_digits)
        })
}

/// An install `<version>-<platform>`, its staging `.<version>-<pid>-<nanos>` or the copy an
/// install set aside, `.<version>-<platform>.replaced`
fn is_nvrtc_dir(name: &str) -> bool {
    let (hidden, n) = match name.strip_prefix('.') {
        Some(n) => (true, n),
        None => (false, name),
    };
    let n = match n.strip_suffix(".replaced") {
        Some(n) if hidden => n,
        Some(_) => return false,
        None => n,
    };
    let Some((version, rest)) = n.split_once('-') else {
        return false;
    };
    version.contains('.')
        && version.split('.').all(is_digits)
        && !rest.is_empty()
        && rest
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b == b'-' || b == b'_')
}

/// A `Cache::scratch` directory, `<tag>-<pid>-<nanos>-<seq>`, as are the C-compiler probe
/// directories releases before the C backend was removed left
pub(crate) fn is_scratch_dir(name: &str) -> bool {
    let mut parts = name.rsplitn(4, '-');
    let numbers = (&mut parts).take(3).all(is_digits);
    numbers
        && parts.next().is_some_and(|tag| {
            !tag.is_empty()
                && tag
                    .bytes()
                    .all(|b| b.is_ascii_lowercase() || b.is_ascii_digit() || b == b'-')
        })
}

fn is_runtime_lock_name(name: &str) -> bool {
    name.strip_prefix(RUNTIME_LOCK_PREFIX)
        .and_then(|n| n.strip_suffix(LOCK_SUFFIX))
        .is_some_and(|h| is_hex(h, 16))
}

/// Tries to acquire exclusive non-blocking locks on every existing legacy lock file
/// (`build.lock`, `runtime-<hash>.lock`, `code/write.lock`) that older `warpspec` versions
/// without `cache.lock` coordinate through. Returns `Ok(None)` if any lock is held right now,
/// or `Ok(Some(locks))` holding them until dropped
pub(crate) fn try_acquire_legacy_locks(root: &Path) -> std::io::Result<Option<Vec<File>>> {
    let mut rels: Vec<PathBuf> = vec![
        PathBuf::from(BUILD_LOCK),
        Path::new(CODE).join(code_cache::LOCK),
    ];
    if let Ok(entries) = std::fs::read_dir(root) {
        for item in entries.flatten() {
            if let Ok(ft) = item.file_type()
                && FileKind::of(ft) == FileKind::File
                && let Some(name) = item.file_name().to_str()
                && is_runtime_lock_name(name)
            {
                rels.push(PathBuf::from(name));
            }
        }
    }
    let mut held = Vec::new();
    for rel in rels {
        let file = match warpspec_cachefile::open_existing_lock_under(root, &rel) {
            Ok(Some(f)) => f,
            Ok(None) => continue,
            // a symlink or non-regular file standing in for a lock is foreign, not a lock
            Err(e) if e.kind() == std::io::ErrorKind::InvalidInput => continue,
            Err(e) => return Err(e),
        };
        match file.try_lock() {
            Ok(()) => held.push(file),
            Err(std::fs::TryLockError::WouldBlock) => return Ok(None),
            Err(std::fs::TryLockError::Error(e)) => return Err(e),
        }
    }
    Ok(Some(held))
}

/// Who may delete from the cache now
pub enum Maintenance {
    /// No process is using the cache, and none can start until this is dropped
    Held(Vec<File>),
    /// A process holds the cache's in-use lock or a legacy build/runtime/code lock, so nothing
    /// may be deleted
    Busy,
}

/// Takes the cache's in-use lock and any existing legacy locks (`build.lock`, `runtime-*.lock`,
/// `code/write.lock`) exclusively without waiting, for deleting from the cache at `root`, which
/// exists
pub fn maintenance(root: &Path) -> std::io::Result<Maintenance> {
    let path = root.join(IN_USE_LOCK);
    if let Ok(meta) = std::fs::symlink_metadata(&path)
        && !meta.is_file()
    {
        return Err(std::io::Error::new(
            std::io::ErrorKind::InvalidInput,
            format!("{} is not a regular file", path.display()),
        ));
    }
    let file = File::options()
        .create(true)
        .truncate(false)
        .write(true)
        .open(&path)?;
    match file.try_lock() {
        Ok(()) => {}
        Err(std::fs::TryLockError::WouldBlock) => return Ok(Maintenance::Busy),
        Err(std::fs::TryLockError::Error(e)) => return Err(e),
    }
    let Some(mut locks) = try_acquire_legacy_locks(root)? else {
        return Ok(Maintenance::Busy);
    };
    locks.push(file);
    Ok(Maintenance::Held(locks))
}

/// `~/.cache/warpspec`
#[cfg(not(windows))]
fn default_root() -> Result<PathBuf> {
    let home = std::env::var_os("HOME")
        .filter(|v| !v.is_empty())
        .ok_or_else(|| eyre!("no cache directory: set HOME, WARPSPEC_CACHE_DIR or --cache-dir"))?;
    Ok(PathBuf::from(home).join(".cache").join("warpspec"))
}

/// `%LOCALAPPDATA%\warpspec`, which stays on this machine rather than roaming with the profile
#[cfg(windows)]
fn default_root() -> Result<PathBuf> {
    let local = std::env::var_os("LOCALAPPDATA")
        .filter(|v| !v.is_empty())
        .ok_or_else(|| {
            eyre!("no cache directory: set LOCALAPPDATA, WARPSPEC_CACHE_DIR or --cache-dir")
        })?;
    Ok(PathBuf::from(local).join("warpspec"))
}

/// A scratch directory, removed with everything in it when dropped
#[derive(Debug)]
pub struct Scratch(PathBuf);

impl Scratch {
    pub fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for Scratch {
    fn drop(&mut self) {
        // a directory renamed into place is gone from here already
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// Lowercase hex SHA-256 of `bytes`
fn hash_bytes(bytes: &[u8]) -> String {
    Sha256::digest(bytes)
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect()
}

/// Lowercase hex SHA-256 over `parts`, each length-prefixed so that no two part lists
/// hash the same
pub fn hash_parts<'a>(parts: impl IntoIterator<Item = &'a [u8]>) -> String {
    let mut h = Sha256::new();
    for p in parts {
        h.update((p.len() as u64).to_le_bytes());
        h.update(p);
    }
    h.finalize().iter().map(|b| format!("{b:02x}")).collect()
}

/// Whether digests are remembered, which takes `file_identity`'s inode and change time.
/// Windows exposes neither on stable Rust, and a file replaced there with its old size and
/// modification time would keep the old digest, so it hashes every time
const MEMO: bool = cfg!(unix);

/// What identifies the file at `path` without reading it: its path, size and modification
/// time, and on Unix its device, inode and change time, which no tool sets back, so a file
/// rewritten in place with its old size and modification time still gets another
pub fn file_identity(path: &Path) -> Option<String> {
    let meta = std::fs::metadata(path).ok()?;
    let modified = meta
        .modified()
        .ok()?
        .duration_since(SystemTime::UNIX_EPOCH)
        .ok()?
        .as_nanos();
    #[cfg(unix)]
    let extra = {
        use std::os::unix::fs::MetadataExt;
        format!(
            "{} {} {}.{}",
            meta.dev(),
            meta.ino(),
            meta.ctime(),
            meta.ctime_nsec()
        )
    };
    #[cfg(not(unix))]
    let extra = String::new();
    Some(hash_parts([
        path.as_os_str().as_encoded_bytes(),
        &meta.len().to_le_bytes(),
        &modified.to_le_bytes(),
        extra.as_bytes(),
    ]))
}

/// Writes `bytes` to `to` through a temporary file and a rename, so no reader sees part of it
fn write_atomic(to: &Path, bytes: &[u8]) -> Result<()> {
    let dir = to.parent().expect("a cache file has a parent");
    std::fs::create_dir_all(dir).wrap_err_with(|| format!("create {}", dir.display()))?;
    let tmp = to.with_extension(format!("partial-{}", std::process::id()));
    std::fs::write(&tmp, bytes).wrap_err_with(|| format!("write {}", tmp.display()))?;
    std::fs::rename(&tmp, to)
        .wrap_err_with(|| format!("rename {} to {}", tmp.display(), to.display()))
}

/// Copies `from` to `to` through a temporary file and a rename, keeping the permissions
pub fn copy_atomic(from: &Path, to: &Path) -> Result<()> {
    let tmp = to.with_extension(format!("partial-{}", std::process::id()));
    std::fs::copy(from, &tmp)
        .wrap_err_with(|| format!("copy {} to {}", from.display(), tmp.display()))?;
    std::fs::rename(&tmp, to)
        .wrap_err_with(|| format!("rename {} to {}", tmp.display(), to.display()))
}

#[cfg(test)]
mod tests {
    use std::path::{Path, PathBuf};

    use super::{Cache, CacheLimit, DEFAULT_MAX, parse_bytes, parse_limit};

    /// The digest is remembered for the file as it is, and a rewrite of the file is hashed
    /// again; a script has none
    #[test]
    fn an_executable_s_digest_is_remembered_until_it_changes() {
        let dir = tempfile::tempdir().unwrap();
        let cache = Cache::for_test(dir.path().join("cache"));
        let exe = dir.path().join("tla-gpu-gen");
        std::fs::write(&exe, b"generator one").unwrap();
        assert!(cache.known_digest(&exe, true).is_none());
        let one = cache.digest(&exe, true).unwrap();
        assert_eq!(
            one,
            "a738335ecd000a6b220df198f739ba0da3a23e8124749c2384fd3d1ac6fcff31"
        );
        assert_eq!(
            cache.known_digest(&exe, true).map(|k| k.digest).as_deref(),
            Some(one.as_str())
        );

        // the same length, so only the file's identity tells the two apart: its inode and
        // change time on Unix, while elsewhere only the modification time could, which a
        // coarse clock may leave unchanged
        std::fs::write(&exe, b"generator two").unwrap();
        #[cfg(unix)]
        assert!(cache.known_digest(&exe, true).is_none());
        let two = "8b955764476ffd9487a715966495f11c70277882af5f7e61df78aca27bf7fd0d";
        #[cfg(unix)]
        assert_eq!(cache.digest(&exe, true).as_deref(), Some(two));

        // with no memo, as on Windows, the digest is hashed up front, so a lookup keyed on it
        // still hits, and nothing is remembered
        let bare = Cache::for_test(dir.path().join("bare"));
        assert_eq!(
            bare.known_digest(&exe, false).map(|k| k.digest).as_deref(),
            Some(two)
        );
        assert_eq!(bare.digest(&exe, false).as_deref(), Some(two));
        assert!(!bare.root.join("digests").exists());

        let script = dir.path().join("launcher");
        std::fs::write(&script, b"#!/bin/sh\nexec tla-gpu-gen \"$@\"\n").unwrap();
        assert_eq!(cache.exe_digest(&script), None);
    }

    #[test]
    fn each_runtime_builds_in_its_own_target_dir() {
        let cache = Cache::for_test(PathBuf::from("/cache"));
        assert_eq!(cache.target_dir("0a1b"), Path::new("/cache/targets/0a1b"));
        assert_ne!(cache.target_dir("0a1b"), cache.target_dir("2c3d"));
    }

    #[test]
    fn default_cap_is_128_mib_and_limits_parse() {
        assert_eq!(DEFAULT_MAX, 128 * 1024 * 1024);
        assert_eq!(parse_limit("0"), Ok(CacheLimit::Bytes(0)));
        assert_eq!(parse_limit("128M"), Ok(CacheLimit::Bytes(128 << 20)));
        assert_eq!(parse_limit("2GiB"), Ok(CacheLimit::Bytes(2 << 30)));
        assert_eq!(parse_limit("unlimited"), Ok(CacheLimit::Unlimited));
        assert_eq!(parse_limit("UNLIMITED"), Ok(CacheLimit::Unlimited));
        assert_eq!(parse_bytes("1_024K"), Ok(1 << 20));
        assert!(parse_limit("").is_err());
        assert!(parse_limit("-1").is_err());
        assert!(parse_limit("5Q").is_err());
        assert!(parse_limit("lots").is_err());
        assert!(parse_limit("99999999999T").is_err());
    }
}
