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
//! budget (`DEFAULT_MAX` = 128 MiB, configurable via `WARPSPEC_CACHE_MAX` or `--cache-max`) by
//! write-time-only auto-eviction ([`evict`]). Downloaded `nvrtc/`, active lock files, scratch
//! and spill directories, active entries, and foreign files are never evicted

pub mod evict;
pub mod model_lock;

use std::collections::BTreeSet;
use std::fs::File;
use std::io::Read;
use std::path::{Component, Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Mutex};
use std::time::{Duration, SystemTime};

use color_eyre::eyre::{Result, WrapErr, eyre};
use sha2::{Digest, Sha256};

use crate::generator::Generated;
use crate::zero_rustc::code_cache::{self, CodeCache, CodeEntry};

/// Environment variable configuring the total managed cache cap (bytes with optional K, M, G, T
/// suffix, `0`, or `unlimited`)
pub const ENV_MAX: &str = "WARPSPEC_CACHE_MAX";

/// Default total managed cache cap: 128 MiB
pub const DEFAULT_MAX: u64 = 128 << 20;

/// How old an entry's modification time may grow before a warm hit refreshes it
pub const TOUCH_AFTER: Duration = Duration::from_secs(3600);

/// How old a `.partial-<pid>` or `.<pid>.tmp` file must be before write-time eviction treats it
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

    /// Renders this limit as a CLI argument value (`--cache-max`)
    pub fn as_arg(self) -> String {
        match self {
            Self::Bytes(n) => n.to_string(),
            Self::Unlimited => "unlimited".to_string(),
        }
    }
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

/// The cache root, policy, and active-entry protection for one process
#[derive(Clone, Debug)]
pub struct Cache {
    pub root: PathBuf,
    /// The shared in-use lock (`IN_USE_LOCK`), held while any clone lives, so `warpspec
    /// cache clean` and `prune` wait for this process to finish with the cache
    pub _in_use: Option<Arc<File>>,
    policy: CachePolicy,
    /// Canonical entry roots actively read or written by this process, never evicted by it
    active: Arc<Mutex<BTreeSet<PathBuf>>>,
    /// Shared locks held on the `models/<key>.lock` of every model this process claimed, so
    /// concurrent processes never evict a model directory while it is written or used
    _model_locks: Arc<Mutex<Vec<File>>>,
}

impl Cache {
    /// `--cache-dir`, else `$WARPSPEC_CACHE_DIR`, `$XDG_CACHE_HOME/warpspec` or the platform's
    /// default (`default_root`), created when missing, with cache policy from the environment
    pub fn locate(flag: Option<&Path>) -> Result<Self> {
        Self::locate_with(flag, None)
    }

    /// Like [`Self::locate`], applying an optional `--cache-max` override
    pub fn locate_with(flag: Option<&Path>, max: Option<CacheLimit>) -> Result<Self> {
        let policy = CachePolicy::resolve(max).map_err(|e| eyre!("{e}"))?;
        let root = Self::resolve(flag)?;
        std::fs::create_dir_all(&root)
            .wrap_err_with(|| format!("create cache directory {}", root.display()))?;
        let path = root.join(IN_USE_LOCK);
        let lock = File::options()
            .create(true)
            .truncate(false)
            .write(true)
            .open(&path)
            .wrap_err_with(|| format!("open {}", path.display()))?;
        lock.lock_shared()
            .wrap_err_with(|| format!("lock {}", path.display()))?;
        Ok(Self {
            root,
            _in_use: Some(Arc::new(lock)),
            policy,
            active: Arc::new(Mutex::new(BTreeSet::new())),
            _model_locks: Arc::new(Mutex::new(Vec::new())),
        })
    }

    #[cfg(test)]
    pub fn for_test(root: PathBuf) -> Self {
        Self::for_test_with(root, CachePolicy::default_policy())
    }

    #[cfg(test)]
    pub fn for_test_with(root: PathBuf, policy: CachePolicy) -> Self {
        Self {
            root,
            _in_use: None,
            policy,
            active: Arc::new(Mutex::new(BTreeSet::new())),
            _model_locks: Arc::new(Mutex::new(Vec::new())),
        }
    }

    /// Marks the cache entry containing `path` as active for this session so write-time
    /// eviction never removes it
    pub fn protect(&self, path: &Path) {
        if let Some(root) = entry_root(&self.root, path) {
            self.active
                .lock()
                .unwrap_or_else(|p| p.into_inner())
                .insert(root);
        }
    }

    /// Removes `path`'s entry from this session's active set once it is no longer planned for use
    pub fn unprotect(&self, path: &Path) {
        if let Some(root) = entry_root(&self.root, path) {
            self.active
                .lock()
                .unwrap_or_else(|p| p.into_inner())
                .remove(&root);
        }
    }

    /// Claims `model_dir` for this process before it is created, written or read: protects it
    /// from this process's eviction and holds its `models/<key>.lock` shared until the process
    /// exits, so no concurrent `warpspec` evicts it ([`model_lock`])
    pub fn claim_model(&self, model_dir: &Path) -> std::io::Result<()> {
        self.protect(model_dir);
        let lock = model_lock::acquire_shared(model_dir)?;
        self._model_locks
            .lock()
            .unwrap_or_else(|p| p.into_inner())
            .push(lock);
        Ok(())
    }

    /// Runs write-time eviction across all managed areas, protecting all entries active in
    /// this session. No-op when `WARPSPEC_CACHE_MAX=unlimited`
    pub fn evict(&self) -> evict::Evicted {
        if self.policy.total == CacheLimit::Unlimited {
            return evict::Evicted::default();
        }
        let protected = self
            .active
            .lock()
            .unwrap_or_else(|p| p.into_inner())
            .clone();
        evict::evict_cache(&self.root, self.policy.total, &protected)
    }

    /// The Cranelift code cache sharing this cache's root, policy and active-entry protection
    pub fn code_cache(&self) -> CodeCache {
        CodeCache::with_shared(self.root.clone(), self.policy, Arc::clone(&self.active))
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

    /// Kernels warpspec-ptx wrote, by model
    pub fn ptx_dir(&self) -> PathBuf {
        self.root.join(PTX)
    }

    /// Kernels NVRTC compiled, by model
    pub fn cuda_dir(&self) -> PathBuf {
        self.root.join(CUDA)
    }

    /// Where a search spills states it cannot hold in memory
    pub fn spill_dir(&self) -> PathBuf {
        self.root.join(SPILL)
    }

    /// cuda-oxide's cargo target directory for `arch`
    pub fn oxide_target_dir(&self, arch: &str) -> PathBuf {
        self.root.join(OXIDE_TARGETS).join(arch)
    }

    /// The generation recorded for the generator inputs `key` (`generator::input_key`).
    /// Warm hits touch the file at most once per hour and never run eviction
    pub fn recorded(&self, key: &str) -> Option<Generated> {
        let (path, modified, parsed) = self.read_recorded(key)?;
        touch_if_stale(&path, modified);
        self.protect(&path);
        Some(parsed)
    }

    /// Side-effect-free lookup of a recorded generation, for speculative runs that must not
    /// touch mtimes or mutate session protection before being selected
    pub fn recorded_readonly(&self, key: &str) -> Option<Generated> {
        self.read_recorded(key).map(|(_, _, parsed)| parsed)
    }

    fn read_recorded(&self, key: &str) -> Option<(PathBuf, Option<SystemTime>, Generated)> {
        let path = self.inputs_file(key);
        let mut file = File::open(&path).ok()?;
        let modified = file.metadata().and_then(|m| m.modified()).ok();
        let mut text = Vec::new();
        file.read_to_end(&mut text).ok()?;
        let parsed: Generated = serde_json::from_slice(&text).ok()?;
        Some((path, modified, parsed))
    }

    /// Records `generated` as what the generator wrote for the inputs `key` without running
    /// eviction, so a caller batching multiple cache writes can evict once afterwards
    pub fn record_without_evict(&self, key: &str, generated: &Generated) -> Result<()> {
        let path = self.inputs_file(key);
        let dir = path.parent().expect("inputs/<key>.json has a parent");
        std::fs::create_dir_all(dir).wrap_err_with(|| format!("create {}", dir.display()))?;
        let tmp = path.with_extension(format!("partial-{}", std::process::id()));
        std::fs::write(&tmp, serde_json::to_vec(generated)?)
            .wrap_err_with(|| format!("write {}", tmp.display()))?;
        std::fs::rename(&tmp, &path)
            .wrap_err_with(|| format!("rename {} to {}", tmp.display(), path.display()))?;
        self.protect(&path);
        Ok(())
    }

    /// Records `generated` as what the generator wrote for the inputs `key`, then runs bounded
    /// write-time eviction
    #[cfg(test)]
    #[allow(dead_code)]
    pub fn record(&self, key: &str, generated: &Generated) -> Result<()> {
        self.record_without_evict(key, generated)?;
        self.evict();
        Ok(())
    }

    fn inputs_file(&self, key: &str) -> PathBuf {
        self.root.join(INPUTS).join(format!("{key}.json"))
    }

    /// Lowercase hex SHA-256 of the executable at `path` before the program runs: remembered
    /// by an earlier `exe_digest` of the file as it is now, which takes no reading of the file,
    /// or, where this platform remembers none (`MEMO`), hashed now, so a lookup keyed on it
    /// still finds what earlier checks recorded
    pub fn known_exe_digest(&self, path: &Path) -> Option<String> {
        self.known_digest(path, MEMO, true)
    }

    /// Side-effect-free variant of [`Self::known_exe_digest`] for speculative runs: never
    /// touches memo timestamps or mutates session protection
    pub fn known_exe_digest_readonly(&self, path: &Path) -> Option<String> {
        self.known_digest(path, MEMO, false)
    }

    fn known_digest(&self, path: &Path, memo: bool, touch: bool) -> Option<String> {
        if !memo {
            return self.compute_digest(path, false).map(|d| d.digest);
        }
        let id = file_identity(path)?;
        let memo_path = self.digest_memo(&id);
        let mut file = File::open(&memo_path).ok()?;
        let modified = file.metadata().and_then(|m| m.modified()).ok();
        let mut text = String::new();
        file.read_to_string(&mut text).ok()?;
        let (who, digest) = text.split_once('\n')?;
        let ok = who == id && digest.len() == 64;
        if ok {
            if touch {
                touch_if_stale(&memo_path, modified);
                self.protect(&memo_path);
            }
            Some(digest.to_string())
        } else {
            None
        }
    }

    /// Computes the executable's digest without writing to `digests/` or running eviction, so a
    /// speculative run can return it in memory and publish only if selected
    pub fn compute_exe_digest(&self, path: &Path) -> Option<ComputedDigest> {
        self.compute_digest(path, MEMO)
    }

    fn compute_digest(&self, path: &Path, memo: bool) -> Option<ComputedDigest> {
        if memo && let Some(digest) = self.known_digest(path, true, false) {
            return Some(ComputedDigest {
                digest,
                memo_id: None,
            });
        }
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

    /// Writes a previously computed digest memo to `digests/` without running eviction,
    /// returning true when a file was written
    pub fn publish_exe_digest(&self, computed: &ComputedDigest) -> bool {
        let Some(id) = &computed.memo_id else {
            return false;
        };
        let memo_path = self.digest_memo(id);
        if write_atomic(&memo_path, format!("{id}\n{}", computed.digest).as_bytes()).is_ok() {
            self.protect(&memo_path);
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
        if memo && let Some(d) = self.known_digest(path, true, true) {
            return Some(d);
        }
        let computed = self.compute_digest(path, memo)?;
        if self.publish_exe_digest(&computed) {
            self.evict();
        }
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

    /// Holds the shared use lock for runtime `hash` (`runtime-<hash>.lock`) until dropped, so
    /// no concurrent warpspec of another version can evict `bundled/<hash>/` or `runtime/<hash>/`
    /// while this process reads them
    pub fn runtime_use_lock(&self, hash: &str) -> Result<File> {
        std::fs::create_dir_all(&self.root)
            .wrap_err_with(|| format!("create {}", self.root.display()))?;
        let path = self.root.join(runtime_lock_name(hash));
        let file = open_lock_file(&path)?;
        file.lock_shared()
            .wrap_err_with(|| format!("lock {}", path.display()))?;
        Ok(file)
    }

    /// Holds the exclusive install lock for runtime `hash` (`runtime-<hash>.install.lock`) until
    /// dropped, serializing concurrent repairs of `bundled/<hash>/` or `runtime/<hash>/` without
    /// conflicting with long-lived shared readers on `runtime-<hash>.lock`
    pub fn runtime_install_lock(&self, hash: &str) -> Result<File> {
        std::fs::create_dir_all(&self.root)
            .wrap_err_with(|| format!("create {}", self.root.display()))?;
        let path = self.root.join(runtime_install_lock_name(hash));
        let file = open_lock_file(&path)?;
        file.lock()
            .wrap_err_with(|| format!("lock {}", path.display()))?;
        Ok(file)
    }

    /// Holds the build lock until dropped. Runner builds share `targets/<hash>/`, and each copies
    /// the binary cargo writes at one fixed path out of it, so they take turns
    pub fn build_lock(&self, on_wait: impl FnOnce()) -> Result<File> {
        let path = self.root.join(BUILD_LOCK);
        let file = File::options()
            .create(true)
            .truncate(false)
            .write(true)
            .open(&path)
            .wrap_err_with(|| format!("open {}", path.display()))?;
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

/// Refreshes `path`'s modification time only if `modified` is older than [`TOUCH_AFTER`],
/// keeping LRU order fresh without a write on every warm hit
pub fn touch_if_stale(path: &Path, modified: Option<SystemTime>) {
    let stale = modified
        .and_then(|m| SystemTime::now().duration_since(m).ok())
        .is_some_and(|age| age > TOUCH_AFTER);
    if stale {
        let _ = File::options()
            .write(true)
            .open(path)
            .and_then(|f| f.set_modified(SystemTime::now()));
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

pub fn runtime_install_lock_name(hash: &str) -> String {
    format!("{RUNTIME_LOCK_PREFIX}{hash}.install{LOCK_SUFFIX}")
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
/// Serializes write-time auto-eviction across concurrent processes
pub const EVICT_LOCK: &str = "evict.lock";
/// Every process that locates the cache holds this shared, and `warpspec cache clean` and
/// `prune` hold it exclusively, so they never delete what a running check is using
pub const IN_USE_LOCK: &str = "cache.lock";
/// The lock `nvrtc_install::lock` takes, inside `nvrtc/`
pub const NVRTC_INSTALL_LOCK: &str = "install.lock";
const RUNTIME_LOCK_PREFIX: &str = "runtime-";
/// The runtime locks, `runtime-<hash>.lock`, as reports name them together
pub const RUNTIME_LOCKS: &str = "runtime-*.lock";
/// The per-model locks, `models/<key>.lock`, as reports name them together
pub const MODEL_LOCKS: &str = "models/*.lock";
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
    /// The lock files concurrent processes coordinate through, which nothing deletes but a
    /// model's `models/<key>.lock`, unlinked under its own lock once its model is gone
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

    /// Whether this area counts toward the unified cache cap and is subject to write-time
    /// eviction and `warpspec cache prune`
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
            .is_some_and(|h| {
                let h = h.strip_suffix(".install").unwrap_or(h);
                is_hex(h, 16)
            });
        if name == BUILD_LOCK || name == IN_USE_LOCK || name == EVICT_LOCK || runtime_lock {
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

/// The area of `name`, a child of the top-level directory `top`: `top`'s own when its name
/// and file kind are ones warpspec writes there, `Locks` for a lock, and `Other` for anything
/// else (including symlinks, special files, or a user's file), so `clean`, `prune` and
/// auto-eviction delete only what warpspec wrote
pub fn child_area(top: &str, name: &str, kind: FileKind) -> Area {
    if kind == FileKind::Special {
        return Area::Other;
    }
    let Some(area) = Area::of_dir(top) else {
        return Area::Other;
    };
    let is_dir = kind == FileKind::Dir;
    let is_file = kind == FileKind::File;
    let ours = match top {
        MODELS if is_file && model_lock::key_of(name).is_some() => return Area::Locks,
        MODELS => is_dir && is_model_key(name),
        INPUTS => {
            let (base, _) = split_partial(name);
            is_file
                && (is_hex(base, 64) || base.strip_suffix(".json").is_some_and(|k| is_hex(k, 64)))
        }
        DIGESTS => {
            let (base, _) = split_partial(name);
            is_file && is_hex(base, 32)
        }
        CODE if is_file && name == code_cache::LOCK => return Area::Locks,
        CODE => is_file && code_cache::is_cache_file(name),
        TARGETS | RUNTIME | BUNDLED => is_dir && is_hex(name, 16),
        OXIDE_TARGETS => is_dir && name.strip_prefix("sm_").is_some_and(is_digits),
        // legacy `target/` is classified atomically as one tree by `is_legacy_target`, never
        // child-by-child, so its marker cannot be separated from its build artifacts
        LEGACY_TARGET => false,
        PTX | CUDA => is_file && is_kernel_file(name),
        NVRTC if is_file && name == NVRTC_INSTALL_LOCK => return Area::Locks,
        NVRTC => is_dir && is_nvrtc_dir(name),
        TMP => is_dir && is_scratch_dir(name),
        SPILL => {
            is_dir
                && name
                    .strip_prefix("warpspec-spill-")
                    .and_then(|r| r.split_once('-'))
                    .is_some_and(|(pid, nanos)| is_digits(pid) && is_digits(nanos))
        }
        _ => false,
    };
    if ours { area } else { Area::Other }
}

/// Classifies one child of `top` into its [`Area`] and [`Retention`] policy
pub fn classify_child(
    top: &str,
    name: &str,
    kind: FileKind,
    modified: Option<SystemTime>,
    now: SystemTime,
    versions: &ActiveVersions,
) -> (Area, Retention) {
    let area = child_area(top, name, kind);
    if !area.is_managed() {
        return (area, Retention::NeverEvict);
    }
    let stale_partial = |m: Option<SystemTime>| {
        if m.is_some_and(|t| now.duration_since(t).is_ok_and(|age| age > PARTIAL_AGE)) {
            Retention::StaleVersion
        } else {
            Retention::NeverEvict
        }
    };
    let retention = match top {
        INPUTS | DIGESTS if split_partial(name).1 => stale_partial(modified),
        PTX | CUDA if is_kernel_tmp(name) => stale_partial(modified),
        CODE => match code_cache::classify_entry(name, versions.code_build) {
            Some(CodeEntry::Partial) => stale_partial(modified),
            Some(CodeEntry::StaleBuild) => Retention::StaleVersion,
            Some(CodeEntry::Current) => Retention::Lru,
            None => Retention::NeverEvict,
        },
        RUNTIME | BUNDLED => {
            if name == versions.runtime_hash {
                Retention::ActiveVersion
            } else {
                Retention::StaleVersion
            }
        }
        TARGETS => {
            if name == versions.runtime_hash {
                Retention::Lru
            } else {
                Retention::StaleVersion
            }
        }
        LEGACY_TARGET => Retention::StaleVersion,
        _ => Retention::Lru,
    };
    (area, retention)
}

/// Whether `target_dir` (`<root>/target`) is provably warpspec's legacy shared runner build
/// directory and contains no foreign top-level files or non-release build profiles.
///
/// Refuses any directory beside a `Cargo.toml` (a Rust project root), any symlink, any
/// unexpected top-level entry (such as `debug/` or a user's file), and any Cargo `target/`
/// that lacks warpspec's `tla-gpu-host` release artifacts
pub fn is_legacy_target(root: &Path, target_dir: &Path) -> bool {
    if !matches!(
        std::fs::symlink_metadata(root.join("Cargo.toml")),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound
    ) {
        return false;
    }
    if !std::fs::symlink_metadata(target_dir).is_ok_and(|m| m.is_dir()) {
        return false;
    }
    if !std::fs::symlink_metadata(target_dir.join("CACHEDIR.TAG")).is_ok_and(|m| m.is_file()) {
        return false;
    }
    let Ok(entries) = std::fs::read_dir(target_dir) else {
        return false;
    };
    let mut found_host = false;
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
        let path = item.path();
        match (kind, name) {
            (FileKind::File, "CACHEDIR.TAG" | ".rustc_info.json" | ".cargo-lock") => {}
            (FileKind::Dir, "tmp") => {}
            (FileKind::Dir, "release") => {
                if has_host_artifact(&path) {
                    found_host = true;
                }
            }
            (FileKind::Dir, triple) if is_target_triple(triple) => {
                if !is_legacy_triple_dir(&path, &mut found_host) {
                    return false;
                }
            }
            _ => return false,
        }
    }
    found_host
}

fn is_target_triple(name: &str) -> bool {
    name.contains('-')
        && !name.starts_with('-')
        && !name.ends_with('-')
        && name
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b == b'-' || b == b'_')
}

fn is_legacy_triple_dir(dir: &Path, found_host: &mut bool) -> bool {
    let Ok(entries) = std::fs::read_dir(dir) else {
        return false;
    };
    let mut saw_release = false;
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
        let path = item.path();
        match (kind, name) {
            (FileKind::Dir, "release") => {
                saw_release = true;
                if has_host_artifact(&path) {
                    *found_host = true;
                }
            }
            (FileKind::Dir, "tmp") => {}
            (FileKind::File, ".rustc_info.json" | ".cargo-lock") => {}
            _ => return false,
        }
    }
    saw_release
}

/// Whether `release_dir` holds warpspec's `tla-gpu-host` release binary, dep-info, or
/// Cargo fingerprint directory
fn has_host_artifact(release_dir: &Path) -> bool {
    for file in ["tla-gpu-host", "tla-gpu-host.exe", "tla-gpu-host.d"] {
        if std::fs::symlink_metadata(release_dir.join(file)).is_ok_and(|m| m.is_file()) {
            return true;
        }
    }
    let fp = release_dir.join(".fingerprint");
    if std::fs::symlink_metadata(&fp).is_ok_and(|m| m.is_dir())
        && let Ok(entries) = std::fs::read_dir(&fp)
    {
        for entry in entries.flatten() {
            if entry.file_type().ok().map(FileKind::of) == Some(FileKind::Dir)
                && entry
                    .file_name()
                    .to_str()
                    .is_some_and(|n| n.starts_with("tla-gpu-host-"))
            {
                return true;
            }
        }
    }
    false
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
fn is_scratch_dir(name: &str) -> bool {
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

/// Who may delete from the cache now
pub enum Maintenance {
    /// No process is using the cache, and none can start until this is dropped
    Held(File),
    /// A process holds the cache's in-use lock, so nothing may be deleted
    Busy,
}

/// Takes the cache's in-use lock exclusively without waiting, for deleting from the cache at
/// `root`, which exists
pub fn maintenance(root: &Path) -> std::io::Result<Maintenance> {
    let file = File::options()
        .create(true)
        .truncate(false)
        .write(true)
        .open(root.join(IN_USE_LOCK))?;
    match file.try_lock() {
        Ok(()) => Ok(Maintenance::Held(file)),
        Err(std::fs::TryLockError::WouldBlock) => Ok(Maintenance::Busy),
        Err(std::fs::TryLockError::Error(e)) => Err(e),
    }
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
        assert_eq!(cache.known_digest(&exe, true, true), None);
        let one = cache.digest(&exe, true).unwrap();
        assert_eq!(
            one,
            "a738335ecd000a6b220df198f739ba0da3a23e8124749c2384fd3d1ac6fcff31"
        );
        assert_eq!(
            cache.known_digest(&exe, true, true).as_deref(),
            Some(one.as_str())
        );

        // the same length, so only the file's identity tells the two apart: its inode and
        // change time on Unix, while elsewhere only the modification time could, which a
        // coarse clock may leave unchanged
        std::fs::write(&exe, b"generator two").unwrap();
        #[cfg(unix)]
        assert_eq!(cache.known_digest(&exe, true, true), None);
        let two = "8b955764476ffd9487a715966495f11c70277882af5f7e61df78aca27bf7fd0d";
        #[cfg(unix)]
        assert_eq!(cache.digest(&exe, true).as_deref(), Some(two));

        // with no memo, as on Windows, the digest is hashed up front, so a lookup keyed on it
        // still hits, and nothing is remembered
        let bare = Cache::for_test(dir.path().join("bare"));
        assert_eq!(bare.known_digest(&exe, false, true).as_deref(), Some(two));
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
