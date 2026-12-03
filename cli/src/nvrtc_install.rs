//! Finding NVRTC, CUDA's runtime compiler, for an NVIDIA GPU check, and installing NVIDIA's
//! own redistributable NVRTC into warpspec's cache when none is found and the download is
//! allowed, so a machine with the NVIDIA driver but no CUDA toolkit can check on its GPU.
//! warpspec ships nothing of NVIDIA's: the libraries come from NVIDIA's download server
//!
//! Discovery itself (`warpspec_cuda::nvrtc::candidates`) looks at `WARPSPEC_NVRTC`, the
//! toolkit `CUDA_HOME` or `CUDA_PATH` names, the default install and the loader's path, then
//! the copies installed here under `<cache>/nvrtc/<version>/`, then Python and conda
//! environments. Only when all of them come up empty does [`Setup::run`] offer the download,
//! and only with consent: `--install-nvrtc`, `WARPSPEC_INSTALL_NVRTC` set to `1`, `true` or
//! `yes`, or a yes at a prompt on an interactive terminal; `warpspec install-nvrtc` asks for
//! it by name. `--json`, a pipe or CI never prompts, and without consent nothing is
//! downloaded: the check gets a blocker whose hint names the download
//!
//! The release is one of the [`RELEASES`] pinned below, from NVIDIA's `redistrib_*.json`
//! manifests: CUDA 13's NVRTC when the driver runs CUDA 13 and the GPU is one CUDA 13
//! compiles for (sm_75 and newer), else CUDA 12.9's, which older drivers and GPUs need. The
//! archive is checked against its pinned SHA-256 before anything is unpacked; only NVRTC, its
//! builtins (which NVRTC opens beside itself) and NVIDIA's license come out of it, into a
//! staging directory renamed into place under a lock, so an interrupted or concurrent
//! install never leaves a half-written copy. Like the Zig installer (`cc_toolchain`), it runs
//! the system's `curl` and `tar`

use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

use warpspec_cuda::nvrtc::{NAMES, Nvrtc, NvrtcError, Opened, Source};
use warpspec_lir::gpu::{Blocker, Kind, SubjectKind};

use crate::cc_toolchain::{ArchiveKind, Consent, Fetch, Prompt, TempDir, sha256_file};

/// NVIDIA's CUDA Toolkit license, which covers the redistributable NVRTC
pub const EULA: &str = "https://docs.nvidia.com/cuda/eula/index.html";

/// One platform's pinned NVRTC archive
#[derive(Clone, Copy, Debug)]
pub struct NvrtcRelease {
    /// NVRTC's own version, such as `12.9.86`
    pub version: &'static str,
    /// The CUDA release whose manifest, `redistrib_<cuda>.json`, lists the archive
    pub cuda: &'static str,
    /// NVIDIA's name for the platform, such as `linux-x86_64`
    pub platform: &'static str,
    pub url: &'static str,
    /// Lowercase hex SHA-256 of the archive, from the manifest
    pub sha256: &'static str,
    pub size: u64,
    pub kind: ArchiveKind,
    /// The oldest compute capability this NVRTC compiles for, such as 75 for sm_75
    pub min_capability: u32,
    /// The CUDA major version a driver must run to load what this NVRTC compiles
    pub driver_major: i32,
}

impl NvrtcRelease {
    /// The directory the archive holds everything under: its file name without the extension
    pub fn top_dir(&self) -> &'static str {
        let file = self.url.rsplit('/').next().unwrap_or(self.url);
        file.strip_suffix(".tar.xz")
            .or_else(|| file.strip_suffix(".zip"))
            .unwrap_or(file)
    }

    /// The archive's size, rounded up to whole megabytes
    pub fn megabytes(&self) -> u64 {
        self.size.div_ceil(1 << 20)
    }

    fn archive_name(&self) -> &'static str {
        match self.kind {
            ArchiveKind::TarXz => "nvrtc.tar.xz",
            ArchiveKind::Zip => "nvrtc.zip",
        }
    }
}

/// The pinned archives, newest NVRTC first, from NVIDIA's `redistrib_13.5.0.json` and
/// `redistrib_12.9.1.json` (12.9.2's lists the same 12.9.86 archives)
pub const RELEASES: &[NvrtcRelease] = &[
    NvrtcRelease {
        version: "13.5.37",
        cuda: "13.5.0",
        platform: "linux-x86_64",
        url: "https://developer.download.nvidia.com/compute/cuda/redist/cuda_nvrtc/linux-x86_64/cuda_nvrtc-linux-x86_64-13.5.37-archive.tar.xz",
        sha256: "aa4df05e6d97304a1443af87690f20a7a38b0fef4169d34cf30c860ba5ee28fa",
        size: 76_824_476,
        kind: ArchiveKind::TarXz,
        min_capability: 75,
        driver_major: 13,
    },
    NvrtcRelease {
        version: "13.5.37",
        cuda: "13.5.0",
        platform: "linux-sbsa",
        url: "https://developer.download.nvidia.com/compute/cuda/redist/cuda_nvrtc/linux-sbsa/cuda_nvrtc-linux-sbsa-13.5.37-archive.tar.xz",
        sha256: "588d2d429bb96ad86826ba4237fafa81d2611568229f8f0d0cb5b738df02f9b8",
        size: 71_796_728,
        kind: ArchiveKind::TarXz,
        min_capability: 75,
        driver_major: 13,
    },
    NvrtcRelease {
        version: "13.5.37",
        cuda: "13.5.0",
        platform: "windows-x86_64",
        url: "https://developer.download.nvidia.com/compute/cuda/redist/cuda_nvrtc/windows-x86_64/cuda_nvrtc-windows-x86_64-13.5.37-archive.zip",
        sha256: "45d0e8df96de8c78e4d6bbc7dbed3f025b11e551a72595959daaabdb879278da",
        size: 345_771_129,
        kind: ArchiveKind::Zip,
        min_capability: 75,
        driver_major: 13,
    },
    NvrtcRelease {
        version: "12.9.86",
        cuda: "12.9.1",
        platform: "linux-x86_64",
        url: "https://developer.download.nvidia.com/compute/cuda/redist/cuda_nvrtc/linux-x86_64/cuda_nvrtc-linux-x86_64-12.9.86-archive.tar.xz",
        sha256: "82913658363892dbc0f2638b070476234476e06e084fed60db861cb7e161a6af",
        size: 114_231_976,
        kind: ArchiveKind::TarXz,
        min_capability: 50,
        driver_major: 12,
    },
    NvrtcRelease {
        version: "12.9.86",
        cuda: "12.9.1",
        platform: "linux-sbsa",
        url: "https://developer.download.nvidia.com/compute/cuda/redist/cuda_nvrtc/linux-sbsa/cuda_nvrtc-linux-sbsa-12.9.86-archive.tar.xz",
        sha256: "fb2d50c791465f333fc2236d2419170cf7a7886f48dd9b967a10f8233c686029",
        size: 53_265_740,
        kind: ArchiveKind::TarXz,
        min_capability: 50,
        driver_major: 12,
    },
    NvrtcRelease {
        version: "12.9.86",
        cuda: "12.9.1",
        platform: "windows-x86_64",
        url: "https://developer.download.nvidia.com/compute/cuda/redist/cuda_nvrtc/windows-x86_64/cuda_nvrtc-windows-x86_64-12.9.86-archive.zip",
        sha256: "1aa0644fa53c8ca34cdc73db17bcc73530557bdd3f582c7bfdbd7916c8b48f65",
        size: 314_608_748,
        kind: ArchiveKind::Zip,
        min_capability: 50,
        driver_major: 12,
    },
];

/// NVIDIA's name for the platform `arch` and `os` (`std::env::consts` names), if it pins one
pub fn platform_for(arch: &str, os: &str) -> Option<&'static str> {
    match (arch, os) {
        ("x86_64", "linux") => Some("linux-x86_64"),
        // server Arm (Grace, DGX Spark); Jetson boards ship their own toolkit
        ("aarch64", "linux") => Some("linux-sbsa"),
        ("x86_64", "windows") => Some("windows-x86_64"),
        _ => None,
    }
}

/// This machine's platform, if one is pinned
pub fn this_platform() -> Option<&'static str> {
    platform_for(std::env::consts::ARCH, std::env::consts::OS)
}

/// The newest release for `platform` that a driver running CUDA `driver` (major, minor) can
/// load and that compiles for compute capability `capability`; with no driver, or one older
/// than every release needs, the release that needs the oldest driver, so kernels built on a
/// machine without the GPU (`WARPSPEC_ARCH`) load on the most drivers
pub fn pick(
    platform: &str,
    driver: Option<(i32, i32)>,
    capability: Option<u32>,
) -> Option<&'static NvrtcRelease> {
    let mut on = RELEASES.iter().filter(|r| r.platform == platform);
    let fits = |r: &&NvrtcRelease| {
        driver.is_some_and(|(major, _)| major >= r.driver_major)
            && capability.is_none_or(|c| c >= r.min_capability)
    };
    on.clone().find(fits).or_else(|| on.next_back())
}

/// The compute capability a target such as `sm_120` names
pub fn capability(arch: &str) -> Option<u32> {
    let rest = arch.strip_prefix("sm_")?;
    let digits = rest
        .find(|c: char| !c.is_ascii_digit())
        .unwrap_or(rest.len());
    rest[..digits].parse().ok()
}

/// Consent to download from `--install-nvrtc`, the value of `WARPSPEC_INSTALL_NVRTC` and
/// whether a person at a terminal can answer a prompt
pub fn consent(flag: bool, env: Option<&str>, interactive: bool) -> Consent {
    let env =
        env.is_some_and(|v| matches!(v.trim().to_ascii_lowercase().as_str(), "1" | "true" | "yes"));
    if flag || env {
        Consent::Granted
    } else if interactive {
        Consent::Ask
    } else {
        Consent::Refused
    }
}

/// [`consent`] with `WARPSPEC_INSTALL_NVRTC` from the environment
pub fn consent_from_env(flag: bool, interactive: bool) -> Consent {
    consent(
        flag,
        std::env::var("WARPSPEC_INSTALL_NVRTC").ok().as_deref(),
        interactive,
    )
}

/// The directory a release installs into under the cache root
pub fn install_dir(cache_root: &Path, release: &NvrtcRelease) -> PathBuf {
    cache_root.join("nvrtc").join(release.version)
}

/// Where an install keeps the libraries: CUDA 13's Windows archives in `bin\x64`, CUDA 12's
/// in `bin`, every Linux archive in `lib`
fn library_dirs(install: &Path) -> Vec<PathBuf> {
    if cfg!(windows) {
        vec![install.join("bin").join("x64"), install.join("bin")]
    } else {
        vec![install.join("lib")]
    }
}

/// The library directories of every install under `<cache>/nvrtc`, `preferred`'s first, then
/// the others newest version first; one listing of one directory
pub fn managed_dirs(cache_root: &Path, preferred: Option<&NvrtcRelease>) -> Vec<PathBuf> {
    let root = cache_root.join("nvrtc");
    let first = preferred.map(|r| install_dir(cache_root, r));
    let mut others: Vec<(Vec<u32>, PathBuf)> = std::fs::read_dir(&root)
        .into_iter()
        .flatten()
        .filter_map(|e| {
            let name = e.ok()?.file_name().into_string().ok()?;
            // staging directories start with a dot, and a version is all numbers
            let version: Vec<u32> = name
                .split('.')
                .map(|p| p.parse().ok())
                .collect::<Option<_>>()?;
            Some((version, root.join(name)))
        })
        .filter(|(_, d)| Some(d) != first.as_ref())
        .collect();
    others.sort_by(|a, b| b.0.cmp(&a.0));
    first
        .into_iter()
        .chain(others.into_iter().map(|(_, d)| d))
        .flat_map(|d| library_dirs(&d))
        .collect()
}

/// The first NVRTC in `dirs`, warpspec's own installs, that opens with its builtins
pub fn load_managed(dirs: &[PathBuf]) -> Result<Nvrtc, NvrtcError> {
    let mut tried = Vec::new();
    let mut searched = Vec::new();
    for dir in dirs {
        let mut any = false;
        for path in NAMES.iter().map(|n| dir.join(n)).filter(|p| p.exists()) {
            any = true;
            match Nvrtc::open(&path, Source::Managed) {
                Ok(n) => return Ok(n),
                Err(Opened::Failed(why)) => tried.push(format!("{}: {why}", path.display())),
                Err(Opened::Broken(e)) => return Err(e),
            }
        }
        if !any {
            searched.push(dir.clone());
        }
    }
    Err(NvrtcError::Missing { tried, searched })
}

/// What to tell a person before downloading `release` into `dir`
pub fn notice(release: &NvrtcRelease, dir: &Path) -> String {
    format!(
        "Download NVRTC {} (CUDA {}, {} MB, checked against its pinned SHA-256) from NVIDIA:\n  {}\ninto {}? NVIDIA licenses it under the CUDA Toolkit EULA: {EULA}",
        release.version,
        release.cuda,
        release.megabytes(),
        release.url,
        dir.display()
    )
}

/// What a check without NVRTC is told to do, naming the download it may allow
fn hint(release: Option<&NvrtcRelease>) -> String {
    match release {
        Some(r) => format!(
            "run `warpspec install-nvrtc` or pass --install-nvrtc (or set WARPSPEC_INSTALL_NVRTC=1) to download NVIDIA's NVRTC {} ({} MB) into warpspec's cache; or install the CUDA toolkit (12 or later), or set WARPSPEC_NVRTC to its NVRTC library",
            r.version,
            r.megabytes()
        ),
        None => format!(
            "install the CUDA toolkit (12 or later), or set WARPSPEC_NVRTC to its NVRTC library; warpspec pins no NVRTC download for {}-{}",
            std::env::consts::ARCH,
            std::env::consts::OS
        ),
    }
}

/// A missing NVRTC, as a GPU blocker
fn blocker(reason: String, hint: String) -> Blocker {
    Blocker::new(Kind::Device, reason, hint).about(SubjectKind::Flag, "--install-nvrtc")
}

/// What finding NVRTC runs against: the cache, the release to offer, consent, and how it
/// finds, downloads and asks
pub struct Setup<'a> {
    /// The warpspec cache root; installs go under `nvrtc/`
    pub cache_root: &'a Path,
    /// The release to install; None when none is pinned for this platform
    pub release: Option<&'a NvrtcRelease>,
    /// `WARPSPEC_NVRTC`, which, when set, is the only NVRTC discovery tries; one that does
    /// not load is the user's to fix, so nothing is downloaded in its place
    pub override_path: Option<PathBuf>,
    pub consent: Consent,
    /// Discovery, given the managed directories in order (`Nvrtc::load_from`)
    pub locate: &'a dyn Fn(&[PathBuf]) -> Result<Nvrtc, NvrtcError>,
    pub fetch: &'a dyn Fetch,
    pub prompt: &'a mut dyn Prompt,
    /// Progress lines on stderr
    pub progress: bool,
}

/// NVRTC, found or just installed
#[derive(Debug)]
pub struct Found {
    pub nvrtc: Nvrtc,
    /// The directory this run installed it into, when it downloaded it
    pub installed: Option<PathBuf>,
}

impl Setup<'_> {
    /// NVRTC from discovery, else the pinned release downloaded with consent; a blocker that
    /// says how to supply one when there is neither
    pub fn run(&mut self) -> Result<Found, Blocker> {
        let managed = managed_dirs(self.cache_root, self.release);
        let missing = match (self.locate)(&managed) {
            Ok(nvrtc) => {
                return Ok(Found {
                    nvrtc,
                    installed: None,
                });
            }
            Err(e @ NvrtcError::Missing { .. }) => e,
            Err(e) => {
                return Err(blocker(
                    format!("NVRTC, CUDA's runtime compiler, does not work: {e}"),
                    hint(None),
                ));
            }
        };
        if let Some(path) = &self.override_path {
            return Err(Blocker::new(
                Kind::Device,
                format!(
                    "WARPSPEC_NVRTC={} does not load as NVRTC, CUDA's runtime compiler: {missing}",
                    path.display()
                ),
                "fix or unset WARPSPEC_NVRTC",
            )
            .about(SubjectKind::Env, "WARPSPEC_NVRTC"));
        }
        let reason = format!("no NVRTC, CUDA's runtime compiler: {missing}");
        let Some(release) = self.release else {
            return Err(blocker(reason, hint(None)));
        };
        let dir = install_dir(self.cache_root, release);
        let allowed = match self.consent {
            Consent::Granted => true,
            Consent::Refused => false,
            Consent::Ask => self.prompt.confirm(&format!(
                "warpspec compiles models for the NVIDIA GPU with NVRTC, CUDA's runtime compiler, and found none.\n{}",
                notice(release, &dir)
            )),
        };
        if !allowed {
            return Err(blocker(reason, hint(Some(release))));
        }
        let installed = (|| {
            // one install per cache at a time; a run that waited may find it installed
            let _lock = lock(self.cache_root)?;
            if let Ok(nvrtc) = (self.locate)(&managed) {
                return Ok((nvrtc, None));
            }
            if self.progress {
                eprintln!(
                    "warpspec: downloading NVRTC {} ({} MB) from {}",
                    release.version,
                    release.megabytes(),
                    release.url
                );
            }
            let dir = install(release, self.cache_root, self.fetch)?;
            (self.locate)(&managed)
                .map(|nvrtc| (nvrtc, Some(dir.clone())))
                .map_err(|e| {
                    format!(
                        "installed NVRTC {} into {}, but it does not load: {e}",
                        release.version,
                        dir.display()
                    )
                })
        })();
        match installed {
            Ok((nvrtc, installed)) => Ok(Found { nvrtc, installed }),
            Err(why) => Err(blocker(
                format!("could not install NVRTC {}: {why}", release.version),
                hint(None),
            )),
        }
    }
}

/// Holds the lock on `<cache>/nvrtc` until dropped, waiting for another holder
pub fn lock(cache_root: &Path) -> Result<std::fs::File, String> {
    let dir = cache_root.join("nvrtc");
    std::fs::create_dir_all(&dir).map_err(|e| format!("create {}: {e}", dir.display()))?;
    let path = dir.join("install.lock");
    let file = std::fs::OpenOptions::new()
        .create(true)
        .truncate(false)
        .write(true)
        .open(&path)
        .map_err(|e| format!("open {}: {e}", path.display()))?;
    file.lock()
        .map_err(|e| format!("lock {}: {e}", path.display()))?;
    Ok(file)
}

/// Whether the archive entry `entry` is one to unpack: NVRTC (`libnvrtc.so*`,
/// `nvrtc64_*.dll`) or its builtins, with their links, from the library directory, or
/// NVIDIA's license. Headers, static and import libraries, stubs and the `.alt` builds stay
/// in the archive
fn wanted(entry: &str, top: &str) -> bool {
    let Some(rest) = entry.strip_prefix(top).and_then(|r| r.strip_prefix('/')) else {
        return false;
    };
    if rest == "LICENSE" {
        return true;
    }
    let Some(name) = ["lib/", "bin/x64/", "bin/"]
        .iter()
        .find_map(|d| rest.strip_prefix(d))
        .filter(|n| !n.is_empty() && !n.contains('/'))
    else {
        return false;
    };
    let linux = name.starts_with("libnvrtc.so") || name.starts_with("libnvrtc-builtins.so");
    let windows = (name.starts_with("nvrtc64_") || name.starts_with("nvrtc-builtins64_"))
        && name.ends_with(".dll")
        && !name.contains(".alt.");
    linux || windows
}

/// `tar`, which on Windows is the system's bsdtar, as that one reads zip archives
fn tar() -> Command {
    if cfg!(windows)
        && let Some(root) = std::env::var_os("SystemRoot")
    {
        let system = Path::new(&root).join("System32").join("tar.exe");
        if system.is_file() {
            return Command::new(system);
        }
    }
    Command::new("tar")
}

/// Runs a `tar` command, its stdout on success
fn run_tar(mut cmd: Command, what: &str) -> Result<String, String> {
    let out = cmd
        .stdin(Stdio::null())
        .output()
        .map_err(|e| format!("run tar: {e}"))?;
    if !out.status.success() {
        return Err(format!(
            "tar could not {what}: {}",
            String::from_utf8_lossy(&out.stderr).trim()
        ));
    }
    Ok(String::from_utf8_lossy(&out.stdout).into_owned())
}

/// Downloads `release`, checks its SHA-256 and unpacks NVRTC, its builtins and the license
/// into `install_dir(cache_root, release)`; the directory it installed into. A copy already
/// there is replaced, since discovery installs only when none loads
pub fn install(
    release: &NvrtcRelease,
    cache_root: &Path,
    fetch: &dyn Fetch,
) -> Result<PathBuf, String> {
    let dest = install_dir(cache_root, release);
    let parent = dest.parent().expect("install_dir has a parent");
    std::fs::create_dir_all(parent).map_err(|e| format!("create {}: {e}", parent.display()))?;
    // staging sits beside the destination so the final rename stays on one file system
    let staging = TempDir(parent.join(format!(
        ".{}-{}-{}",
        release.version,
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .map(|d| d.as_nanos())
            .unwrap_or(0)
    )));
    std::fs::create_dir_all(staging.path())
        .map_err(|e| format!("create {}: {e}", staging.path().display()))?;

    let archive = staging.path().join(release.archive_name());
    fetch.fetch(release.url, &archive)?;
    let got = sha256_file(&archive)?;
    if got != release.sha256 {
        return Err(format!(
            "{} has SHA-256 {got}, not the pinned {}; nothing was installed",
            release.url, release.sha256
        ));
    }

    let top = release.top_dir();
    let mut list = tar();
    list.arg("-tf").arg(&archive);
    let listing = run_tar(list, &format!("list {}", archive.display()))?;
    let members: Vec<&str> = listing
        .lines()
        .map(str::trim_end)
        .filter(|e| wanted(e, top))
        .collect();
    let file_name = |m: &&str| m.rsplit('/').next().unwrap_or(m).to_string();
    let has = |pred: &dyn Fn(&str) -> bool| members.iter().map(file_name).any(|n| pred(&n));
    if !has(&|n| NAMES.contains(&n)) || !has(&|n| n.contains("builtins")) {
        return Err(format!(
            "{} holds no NVRTC library and builtins under {top}/",
            release.url
        ));
    }
    let unpacked = staging.path().join("unpacked");
    std::fs::create_dir_all(&unpacked)
        .map_err(|e| format!("create {}: {e}", unpacked.display()))?;
    let mut extract = tar();
    extract
        .arg("-xf")
        .arg(&archive)
        .arg("-C")
        .arg(&unpacked)
        .args(&members);
    run_tar(extract, &format!("unpack {}", archive.display()))?;

    let from = unpacked.join(top);
    if dest.exists() {
        // the old copy leaves with the staging directory
        let _ = std::fs::rename(&dest, staging.path().join("replaced"));
    }
    match std::fs::rename(&from, &dest) {
        Ok(()) => Ok(dest),
        Err(e) => Err(format!(
            "move {} to {}: {e}",
            from.display(),
            dest.display()
        )),
    }
}

/// NVRTC for a check on a GPU of `arch`, found or, with `consent`, downloaded from NVIDIA
pub fn find_or_install(
    cache_root: &Path,
    arch: &str,
    consent: Consent,
    progress: bool,
) -> Result<Found, Blocker> {
    let driver = warpspec_cuda::driver::Driver::load()
        .ok()
        .and_then(|d| d.version().ok());
    let release = this_platform().and_then(|p| pick(p, driver, capability(arch)));
    Setup {
        cache_root,
        release,
        override_path: std::env::var_os("WARPSPEC_NVRTC")
            .filter(|v| !v.is_empty())
            .map(PathBuf::from),
        consent,
        locate: &|managed| Nvrtc::load_from(managed),
        fetch: &crate::cc_toolchain::Curl,
        prompt: &mut crate::cc_toolchain::Terminal,
        progress,
    }
    .run()
}

/// What `warpspec install-nvrtc` left in the cache
pub struct Installed {
    pub release: &'static NvrtcRelease,
    pub dir: PathBuf,
    /// Whether this run downloaded it, rather than finding it installed
    pub downloaded: bool,
    /// The installed copy, loaded
    pub nvrtc: Nvrtc,
    /// The NVRTC a check uses: discovery's first, which an install it tries earlier, such as
    /// the CUDA toolkit's, may be ahead of this one
    pub selected: Result<Nvrtc, NvrtcError>,
}

/// `warpspec install-nvrtc`: installs the release this machine's driver and GPU (of `arch`,
/// when known) can use into the cache, unless it is there and loads
pub fn install_command(cache_root: &Path, arch: Option<&str>) -> Result<Installed, String> {
    let platform = this_platform().ok_or_else(|| {
        format!(
            "warpspec pins no NVRTC download for {}-{}; install the CUDA toolkit, or set WARPSPEC_NVRTC to its NVRTC library",
            std::env::consts::ARCH,
            std::env::consts::OS
        )
    })?;
    let driver = warpspec_cuda::driver::Driver::load()
        .ok()
        .and_then(|d| d.version().ok());
    let release = pick(platform, driver, arch.and_then(capability))
        .expect("every pinned platform has a release");
    let dir = install_dir(cache_root, release);
    let here = library_dirs(&dir);
    let (nvrtc, downloaded) = match load_managed(&here) {
        Ok(n) => (n, false),
        Err(_) => {
            eprintln!(
                "warpspec: {}",
                notice(release, &dir).replace("? NVIDIA", ". NVIDIA")
            );
            let _lock = lock(cache_root)?;
            match load_managed(&here) {
                Ok(n) => (n, false),
                Err(_) => {
                    install(release, cache_root, &crate::cc_toolchain::Curl)?;
                    let n = load_managed(&here).map_err(|e| {
                        format!(
                            "installed NVRTC {} into {}, but it does not load: {e}",
                            release.version,
                            dir.display()
                        )
                    })?;
                    (n, true)
                }
            }
        }
    };
    Ok(Installed {
        release,
        dir,
        downloaded,
        nvrtc,
        selected: Nvrtc::load_from(&managed_dirs(cache_root, Some(release))),
    })
}

#[cfg(test)]
mod tests {
    #[cfg(unix)]
    use std::cell::Cell;

    use super::*;

    /// Where NVIDIA serves its redistributable CUDA components
    const REDIST: &str = "https://developer.download.nvidia.com/compute/cuda/redist/";

    /// Copies a local file in place of a download, counting the calls
    #[cfg(unix)]
    struct LocalFetch {
        file: PathBuf,
        calls: Cell<u32>,
    }

    #[cfg(unix)]
    impl Fetch for LocalFetch {
        fn fetch(&self, _url: &str, dest: &Path) -> Result<(), String> {
            self.calls.set(self.calls.get() + 1);
            std::fs::copy(&self.file, dest)
                .map(|_| ())
                .map_err(|e| e.to_string())
        }
    }

    /// Answers a prompt with a fixed reply, keeping each question
    #[cfg(unix)]
    struct Answer(bool, Vec<String>);

    #[cfg(unix)]
    impl Prompt for Answer {
        fn confirm(&mut self, message: &str) -> bool {
            self.1.push(message.to_string());
            self.0
        }
    }

    #[test]
    fn pinned_releases_are_nvidia_s_for_each_shipped_platform() {
        for platform in ["linux-x86_64", "linux-sbsa", "windows-x86_64"] {
            let on: Vec<_> = RELEASES.iter().filter(|r| r.platform == platform).collect();
            assert_eq!(on.len(), 2, "{platform}");
            for r in on {
                assert!(
                    r.url
                        .starts_with(&format!("{REDIST}cuda_nvrtc/{platform}/")),
                    "{}",
                    r.url
                );
                assert_eq!(
                    r.top_dir(),
                    format!("cuda_nvrtc-{platform}-{}-archive", r.version)
                );
                assert_eq!(
                    r.kind,
                    if platform.starts_with("windows") {
                        ArchiveKind::Zip
                    } else {
                        ArchiveKind::TarXz
                    }
                );
                assert!(
                    r.cuda
                        .starts_with(&r.version[..r.version.rfind('.').unwrap()])
                );
                assert_eq!(r.sha256.len(), 64);
                assert!(
                    r.sha256
                        .bytes()
                        .all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase())
                );
            }
        }
        // no two pins share an archive or a hash
        for (i, a) in RELEASES.iter().enumerate() {
            for b in &RELEASES[i + 1..] {
                assert!(a.url != b.url && a.sha256 != b.sha256);
            }
        }
        assert_eq!(platform_for("x86_64", "linux"), Some("linux-x86_64"));
        assert_eq!(platform_for("aarch64", "linux"), Some("linux-sbsa"));
        assert_eq!(platform_for("x86_64", "windows"), Some("windows-x86_64"));
        assert_eq!(platform_for("aarch64", "macos"), None);
        assert_eq!(platform_for("aarch64", "windows"), None);
    }

    #[test]
    fn the_driver_and_gpu_pick_the_release() {
        let v = |driver, cap| pick("linux-x86_64", driver, cap).map(|r| r.version);
        // a CUDA 13 driver and a GPU CUDA 13 compiles for get CUDA 13's NVRTC
        assert_eq!(v(Some((13, 0)), Some(120)), Some("13.5.37"));
        assert_eq!(v(Some((13, 2)), Some(75)), Some("13.5.37"));
        // a Pascal or Volta GPU, which CUDA 13 dropped, gets 12.9's on any driver
        assert_eq!(v(Some((13, 0)), Some(61)), Some("12.9.86"));
        assert_eq!(v(Some((13, 0)), Some(70)), Some("12.9.86"));
        // a CUDA 12 driver cannot load CUDA 13's kernels
        assert_eq!(v(Some((12, 4)), Some(120)), Some("12.9.86"));
        // no driver (kernels built ahead for another machine) or an old one: the most
        // widely loadable
        assert_eq!(v(None, Some(120)), Some("12.9.86"));
        assert_eq!(v(Some((11, 8)), Some(86)), Some("12.9.86"));
        assert_eq!(
            pick("windows-x86_64", Some((13, 1)), None)
                .unwrap()
                .platform,
            "windows-x86_64"
        );
        assert!(pick("macos-arm64", Some((13, 0)), Some(120)).is_none());
        assert_eq!(capability("sm_120"), Some(120));
        assert_eq!(capability("sm_90a"), Some(90));
        assert_eq!(capability("compute_90"), None);
    }

    #[test]
    fn consent_needs_a_flag_the_variable_or_a_terminal() {
        assert_eq!(consent(false, None, false), Consent::Refused);
        assert_eq!(consent(false, Some("0"), false), Consent::Refused);
        assert_eq!(consent(false, None, true), Consent::Ask);
        assert_eq!(consent(true, None, false), Consent::Granted);
        assert_eq!(consent(false, Some(" Yes "), false), Consent::Granted);
        assert_eq!(consent(false, Some("1"), true), Consent::Granted);
    }

    #[test]
    fn only_nvrtc_its_builtins_and_the_license_are_unpacked() {
        let top = "cuda_nvrtc-linux-x86_64-12.9.86-archive";
        let keep = [
            "LICENSE",
            "lib/libnvrtc.so",
            "lib/libnvrtc.so.12",
            "lib/libnvrtc.so.12.9.86",
            "lib/libnvrtc-builtins.so",
            "lib/libnvrtc-builtins.so.12.9",
            "lib/libnvrtc-builtins.so.12.9.86",
            "bin/nvrtc64_120_0.dll",
            "bin/nvrtc-builtins64_129.dll",
            "bin/x64/nvrtc64_130_0.dll",
            "bin/x64/nvrtc-builtins64_135.dll",
        ];
        let skip = [
            "",
            "lib/",
            "lib/stubs/libnvrtc.so",
            "lib/libnvrtc.alt.so.12",
            "lib/libnvrtc-builtins.alt.so.12.9.86",
            "lib/libnvrtc_static.a",
            "lib/libnvrtc-builtins_static.a",
            "lib/x64/nvrtc.lib",
            "bin/nvrtc64_120_0.alt.dll",
            "include/nvrtc.h",
            "pkg-config/nvrtc-12.9.pc",
        ];
        for e in keep {
            assert!(wanted(&format!("{top}/{e}"), top), "{e}");
        }
        for e in skip {
            assert!(!wanted(&format!("{top}/{e}"), top), "{e}");
        }
        assert!(!wanted("elsewhere/lib/libnvrtc.so.12", top));
        assert!(!wanted(&format!("{top}x/lib/libnvrtc.so.12"), top));
    }

    #[test]
    fn managed_installs_come_preferred_first_then_newest() {
        let r = tempfile::tempdir().unwrap();
        for v in ["12.9.86", "13.5.37", "13.0.48", ".13.5.37-1-2", "junk"] {
            std::fs::create_dir_all(r.path().join("nvrtc").join(v)).unwrap();
        }
        let twelve = RELEASES.iter().find(|x| x.version == "12.9.86").unwrap();
        let dirs = managed_dirs(r.path(), Some(twelve));
        let lib = |v: &str| library_dirs(&r.path().join("nvrtc").join(v));
        let want: Vec<PathBuf> = [lib("12.9.86"), lib("13.5.37"), lib("13.0.48")].concat();
        assert_eq!(dirs, want);
        // the preferred release comes first even before it is installed
        let none = managed_dirs(&r.path().join("empty"), Some(twelve));
        assert_eq!(none, library_dirs(&r.path().join("empty/nvrtc/12.9.86")));
    }

    /// A stand-in NVRTC built with this machine's `cc`: `nvrtcVersion` reports 77.3
    #[cfg(unix)]
    fn build_lib(src: &str, dir: &Path, out: &Path) {
        let c = dir.join(format!("{}.c", out.file_name().unwrap().to_string_lossy()));
        std::fs::write(&c, src).unwrap();
        let st = Command::new("cc")
            .args(["-shared", "-fPIC", "-o"])
            .arg(out)
            .arg(&c)
            .status()
            .expect("the tests need a cc on PATH");
        assert!(st.success());
    }

    /// A mock NVIDIA archive (tar.gz, as tar reads either): a stand-in NVRTC 77.3 and its
    /// builtins with NVIDIA's links, the license, and the headers, static libraries and stubs
    /// that must stay packed; and a release pinned to its real SHA-256
    #[cfg(unix)]
    fn mock_release(dir: &Path, builtins: bool) -> (NvrtcRelease, PathBuf) {
        let url: &'static str = "https://developer.download.nvidia.com/compute/cuda/redist/cuda_nvrtc/mock/cuda_nvrtc-mock-77.3.1-archive.tar.xz";
        let pack = dir.join(format!("pack-{builtins}"));
        let top = pack.join("cuda_nvrtc-mock-77.3.1-archive");
        let lib = top.join("lib");
        std::fs::create_dir_all(lib.join("stubs")).unwrap();
        std::fs::create_dir_all(top.join("include")).unwrap();
        build_lib(
            "int nvrtcVersion(int *a, int *b) { *a = 77; *b = 3; return 0; }\n",
            dir,
            &lib.join("libnvrtc.so.77.3.1"),
        );
        std::os::unix::fs::symlink("libnvrtc.so.77.3.1", lib.join("libnvrtc.so.13")).unwrap();
        if builtins {
            build_lib(
                "int builtins_stand_in(void) { return 1; }\n",
                dir,
                &lib.join("libnvrtc-builtins.so.77.3.1"),
            );
            std::os::unix::fs::symlink(
                "libnvrtc-builtins.so.77.3.1",
                lib.join("libnvrtc-builtins.so.77.3"),
            )
            .unwrap();
        }
        for (f, body) in [
            ("LICENSE", "NVIDIA"),
            ("include/nvrtc.h", "header"),
            ("lib/libnvrtc_static.a", "static"),
            ("lib/stubs/libnvrtc.so", "stub"),
        ] {
            std::fs::write(top.join(f), body).unwrap();
        }
        let archive = dir.join(format!("mock-{builtins}.tar.gz"));
        let st = Command::new("tar")
            .arg("-czf")
            .arg(&archive)
            .arg("-C")
            .arg(&pack)
            .arg(top.file_name().unwrap())
            .status()
            .unwrap();
        assert!(st.success());
        let release = NvrtcRelease {
            version: "77.3.1",
            cuda: "77.3.0",
            platform: "mock",
            url,
            sha256: String::leak(sha256_file(&archive).unwrap()),
            size: std::fs::metadata(&archive).unwrap().len(),
            kind: ArchiveKind::TarXz,
            min_capability: 0,
            driver_major: 0,
        };
        (release, archive)
    }

    /// The listing of a directory tree, relative paths sorted
    #[cfg(unix)]
    fn tree(dir: &Path) -> Vec<String> {
        let mut out = Vec::new();
        let mut stack = vec![dir.to_path_buf()];
        while let Some(d) = stack.pop() {
            for e in std::fs::read_dir(&d).unwrap() {
                let p = e.unwrap().path();
                if p.is_dir() && !p.is_symlink() {
                    stack.push(p.clone());
                }
                out.push(p.strip_prefix(dir).unwrap().display().to_string());
            }
        }
        out.sort();
        out
    }

    #[cfg(unix)]
    #[test]
    fn install_checks_sha256_and_unpacks_nvrtc_beside_its_builtins() {
        let r = tempfile::tempdir().unwrap();
        let (release, archive) = mock_release(r.path(), true);
        let fetch = LocalFetch {
            file: archive,
            calls: Cell::new(0),
        };
        let cache = r.path().join("cache");

        let wrong = NvrtcRelease {
            sha256: "0000000000000000000000000000000000000000000000000000000000000000",
            ..release
        };
        let err = install(&wrong, &cache, &fetch).unwrap_err();
        assert!(err.contains("not the pinned"), "{err}");
        assert!(!install_dir(&cache, &release).exists());
        // the staging directory is gone too
        assert_eq!(std::fs::read_dir(cache.join("nvrtc")).unwrap().count(), 0);

        let dir = install(&release, &cache, &fetch).unwrap();
        assert_eq!(dir, install_dir(&cache, &release));
        assert_eq!(
            tree(&dir),
            [
                "LICENSE",
                "lib",
                "lib/libnvrtc-builtins.so.77.3",
                "lib/libnvrtc-builtins.so.77.3.1",
                "lib/libnvrtc.so.13",
                "lib/libnvrtc.so.77.3.1",
            ]
        );
        let n = load_managed(&managed_dirs(&cache, Some(&release))).unwrap();
        assert_eq!((n.version, n.source), ((77, 3), Source::Managed));
        assert_eq!(
            n.builtins,
            dir.join("lib/libnvrtc-builtins.so.77.3")
                .display()
                .to_string()
        );
        assert_eq!(std::fs::read_dir(cache.join("nvrtc")).unwrap().count(), 1);

        // an archive without the builtins is refused before anything is unpacked
        let (bare, bare_archive) = mock_release(r.path(), false);
        let bare_fetch = LocalFetch {
            file: bare_archive,
            calls: Cell::new(0),
        };
        let other = r.path().join("other");
        let err = install(&bare, &other, &bare_fetch).unwrap_err();
        assert!(err.contains("holds no NVRTC library and builtins"), "{err}");
        assert!(!install_dir(&other, &bare).exists());
    }

    #[cfg(unix)]
    #[test]
    fn nothing_downloads_without_consent() {
        let r = tempfile::tempdir().unwrap();
        let (release, archive) = mock_release(r.path(), true);
        let fetch = LocalFetch {
            file: archive,
            calls: Cell::new(0),
        };
        let cache = r.path().join("cache");
        // discovery sees only warpspec's installs, as on a machine with no toolkit
        let locate = |managed: &[PathBuf]| load_managed(managed);
        let run = |consent, prompt: &mut Answer| {
            Setup {
                cache_root: &cache,
                release: Some(&release),
                override_path: None,
                consent,
                locate: &locate,
                fetch: &fetch,
                prompt,
                progress: false,
            }
            .run()
        };

        // non-interactive (--json, a pipe, CI): no prompt, no download, a hint naming both
        let mut never = Answer(true, Vec::new());
        let b = run(Consent::Refused, &mut never).unwrap_err();
        assert_eq!((never.1.len(), fetch.calls.get()), (0, 0));
        assert_eq!(b.kind, Kind::Device);
        assert!(b.reason.starts_with("no NVRTC"), "{b}");
        for want in [
            "warpspec install-nvrtc",
            "--install-nvrtc",
            "WARPSPEC_INSTALL_NVRTC=1",
            "WARPSPEC_NVRTC",
            "77.3.1",
        ] {
            assert!(b.hint.contains(want), "{want}: {b}");
        }
        assert_eq!(b.subject.as_ref().unwrap().name, "--install-nvrtc");

        // a no at the prompt downloads nothing either; the question names the source, the
        // version, the size and the license
        let mut no = Answer(false, Vec::new());
        run(Consent::Ask, &mut no).unwrap_err();
        assert_eq!((no.1.len(), fetch.calls.get()), (1, 0));
        for want in [release.url, "77.3.1", "MB", EULA, "SHA-256"] {
            assert!(no.1[0].contains(want), "{want}: {}", no.1[0]);
        }
        assert!(!install_dir(&cache, &release).exists());

        // a yes installs it, and the next run finds it without asking or downloading
        let mut yes = Answer(true, Vec::new());
        let found = run(Consent::Ask, &mut yes).unwrap();
        assert_eq!(found.installed, Some(install_dir(&cache, &release)));
        assert_eq!(found.nvrtc.version, (77, 3));
        assert_eq!(fetch.calls.get(), 1);
        let again = run(Consent::Refused, &mut never).unwrap();
        assert_eq!((again.installed, fetch.calls.get()), (None, 1));
        assert_eq!(never.1.len(), 0);

        // a broken WARPSPEC_NVRTC is the user's to fix: no download replaces it, even granted
        let mut granted = Answer(true, Vec::new());
        let b = Setup {
            cache_root: &r.path().join("override"),
            release: Some(&release),
            override_path: Some(PathBuf::from("/nowhere/libnvrtc.so.13")),
            consent: Consent::Granted,
            locate: &locate,
            fetch: &fetch,
            prompt: &mut granted,
            progress: false,
        }
        .run()
        .unwrap_err();
        assert_eq!(b.hint, "fix or unset WARPSPEC_NVRTC");
        assert!(
            b.reason
                .starts_with("WARPSPEC_NVRTC=/nowhere/libnvrtc.so.13 does not load"),
            "{b}"
        );
        assert_eq!((granted.1.len(), fetch.calls.get()), (0, 1));

        // with no release pinned for the platform, the hint says so
        let none = Setup {
            cache_root: &r.path().join("bare"),
            release: None,
            override_path: None,
            consent: Consent::Granted,
            locate: &locate,
            fetch: &fetch,
            prompt: &mut never,
            progress: false,
        }
        .run()
        .unwrap_err();
        assert!(none.hint.contains("pins no NVRTC download"), "{none}");
        assert_eq!(fetch.calls.get(), 1);
    }

    #[cfg(unix)]
    #[test]
    fn a_granted_install_with_the_wrong_sha256_installs_nothing() {
        let r = tempfile::tempdir().unwrap();
        let (release, archive) = mock_release(r.path(), true);
        let wrong = NvrtcRelease {
            sha256: "1111111111111111111111111111111111111111111111111111111111111111",
            ..release
        };
        let fetch = LocalFetch {
            file: archive,
            calls: Cell::new(0),
        };
        let cache = r.path().join("cache");
        let b = Setup {
            cache_root: &cache,
            release: Some(&wrong),
            override_path: None,
            consent: Consent::Granted,
            locate: &|m: &[PathBuf]| load_managed(m),
            fetch: &fetch,
            prompt: &mut Answer(true, Vec::new()),
            progress: false,
        }
        .run()
        .unwrap_err();
        assert!(b.reason.contains("not the pinned"), "{b}");
        assert_eq!(fetch.calls.get(), 1);
        assert!(!install_dir(&cache, &release).exists());
    }
}
