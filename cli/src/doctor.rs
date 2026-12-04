//! `warpspec doctor`: whether this machine can check specs, and what to fix when it cannot.
//! A check needs `tla-gpu-gen` and a writable cache, so only those fail the doctor; the GPU,
//! Cranelift and a Rust toolchain each only widen what a check can do

use std::path::{Path, PathBuf};
use std::process::Command;

use serde::Serialize;

use crate::cache::Cache;
use crate::cache_cmd::human_bytes;

#[derive(Debug, Serialize)]
pub struct Report {
    /// Whether a CPU check, which needs no rustc and no GPU, can run
    pub ok: bool,
    pub warpspec: Warpspec,
    pub generator: Generator,
    pub cpu: Cpu,
    pub gpu: Gpu,
    pub rust: Rust,
    pub cache: CacheCheck,
    /// What to change, one sentence each
    pub hints: Vec<String>,
}

#[derive(Debug, Serialize)]
pub struct Warpspec {
    pub version: &'static str,
    pub path: Option<PathBuf>,
}

#[derive(Debug, Serialize)]
pub struct Generator {
    pub ok: bool,
    pub path: Option<PathBuf>,
    /// What `tla-gpu-gen --version` reports; None for a generator too old to say
    pub version: Option<String>,
    pub error: Option<String>,
}

#[derive(Debug, Serialize)]
pub struct Cpu {
    pub arch: &'static str,
    pub os: &'static str,
    pub cores: usize,
    pub cranelift: Cranelift,
}

#[derive(Debug, Serialize)]
pub struct Cranelift {
    pub ok: bool,
    /// The target Cranelift compiles models for
    pub target: Option<String>,
    pub error: Option<String>,
}

#[derive(Debug, Serialize)]
#[serde(rename_all = "snake_case")]
#[cfg_attr(
    target_os = "macos",
    expect(dead_code, reason = "the JSON schema is the same on every platform")
)]
pub enum GpuKind {
    Metal,
    Cuda,
    None,
}

#[derive(Debug, Serialize)]
pub struct Gpu {
    pub ok: bool,
    pub backend: GpuKind,
    pub device: Option<String>,
    /// The PTX target, such as `sm_120`, for an NVIDIA GPU
    pub arch: Option<String>,
    /// The CUDA driver's API version, for an NVIDIA GPU
    pub driver: Option<String>,
    /// NVRTC, which compiles a model the PTX emitter refuses and `--simulate`'s kernels on
    /// an NVIDIA GPU; None where there is no NVIDIA GPU
    pub nvrtc: Option<Nvrtc>,
    pub error: Option<String>,
}

#[derive(Debug, Serialize)]
pub struct Nvrtc {
    pub ok: bool,
    pub version: Option<String>,
    pub path: Option<String>,
    pub source: Option<&'static str>,
    pub error: Option<String>,
}

#[derive(Debug, Serialize)]
pub struct Rust {
    pub cargo: Option<String>,
    pub rustc: Option<String>,
    pub note: &'static str,
}

#[derive(Debug, Serialize)]
pub struct CacheCheck {
    pub path: Option<PathBuf>,
    pub exists: bool,
    pub writable: bool,
    pub bytes: u64,
    pub error: Option<String>,
}

const RUST_NOTE: &str =
    "only needed for --cpu-backend rustc and for models that do not lower for Cranelift";

/// Looks over this machine, with the cache at `cache_dir` or where checks put it
pub fn run(cache_dir: Option<&Path>) -> Report {
    let mut hints = Vec::new();
    let warpspec = Warpspec {
        version: env!("CARGO_PKG_VERSION"),
        path: std::env::current_exe().ok(),
    };
    let generator = generator(&mut hints);
    let cpu = cpu(&mut hints);
    let cache = cache(cache_dir, &mut hints);
    let gpu = gpu(cache.path.as_deref(), &mut hints);
    let rust = Rust {
        cargo: tool_version("cargo"),
        rustc: tool_version("rustc"),
        note: RUST_NOTE,
    };
    Report {
        ok: generator.ok && cache.writable,
        warpspec,
        generator,
        cpu,
        gpu,
        rust,
        cache,
        hints,
    }
}

fn generator(hints: &mut Vec<String>) -> Generator {
    let path = match crate::generator::locate() {
        Ok(p) => p,
        Err(stop) => {
            hints.extend(stop.hint.clone());
            return Generator {
                ok: false,
                path: None,
                version: None,
                error: Some(stop.message),
            };
        }
    };
    let run = |arg: &str| crate::proc::output(Command::new(&path).arg(arg));
    let (ok, version, error) = match run("--version") {
        Ok(o) if o.status.success() => {
            let text = String::from_utf8_lossy(&o.stdout);
            let version = text.split_whitespace().last().map(str::to_string);
            (true, version, None)
        }
        // a generator from before `--version` still answers `--help`
        Ok(_) => match run("--help") {
            Ok(o) if o.status.success() => (true, None, None),
            Ok(o) => (
                false,
                None,
                Some(format!(
                    "{} --help exited with {}",
                    path.display(),
                    o.status
                )),
            ),
            Err(e) => (false, None, Some(format!("run {}: {e}", path.display()))),
        },
        Err(e) => (false, None, Some(format!("run {}: {e}", path.display()))),
    };
    if !ok {
        hints.push(
            "tla-gpu-gen does not run: reinstall warpspec, whose release ships both binaries, or set WARPSPEC_GEN to a working tla-gpu-gen".to_string(),
        );
    } else if version.as_deref() != Some(env!("CARGO_PKG_VERSION")) {
        hints.push(format!(
            "tla-gpu-gen is {}, not warpspec's {}: reinstall both from the same release",
            version.as_deref().unwrap_or("an older version"),
            env!("CARGO_PKG_VERSION")
        ));
    }
    Generator {
        ok,
        path: Some(path),
        version,
        error,
    }
}

fn cpu(hints: &mut Vec<String>) -> Cpu {
    let cranelift = match warpspec_cranelift::host_target() {
        Ok(target) => Cranelift {
            ok: true,
            target: Some(target),
            error: None,
        },
        Err(e) => {
            hints.push(
                "Cranelift cannot compile for this CPU, so CPU checks need --cpu-backend c or rustc"
                    .to_string(),
            );
            Cranelift {
                ok: false,
                target: None,
                error: Some(e.to_string()),
            }
        }
    };
    Cpu {
        arch: std::env::consts::ARCH,
        os: std::env::consts::OS,
        cores: std::thread::available_parallelism().map_or(1, |n| n.get()),
        cranelift,
    }
}

fn cache(flag: Option<&Path>, hints: &mut Vec<String>) -> CacheCheck {
    let root = match Cache::resolve(flag) {
        Ok(r) => r,
        Err(e) => {
            hints.push("set WARPSPEC_CACHE_DIR or pass --cache-dir".to_string());
            return CacheCheck {
                path: None,
                exists: false,
                writable: false,
                bytes: 0,
                error: Some(format!("{e:#}")),
            };
        }
    };
    let (writable, error) = match writable(&root) {
        Ok(()) => (true, None),
        Err(e) => {
            hints.push(format!(
                "the cache directory {} is not writable: fix its permissions, or point WARPSPEC_CACHE_DIR or --cache-dir at a writable directory",
                root.display()
            ));
            (false, Some(e))
        }
    };
    let bytes = crate::cache_cmd::status(&root).map_or(0, |s| s.total_bytes);
    CacheCheck {
        exists: root.is_dir(),
        path: Some(root),
        writable,
        bytes,
        error,
    }
}

/// Whether a file can be made in `root`, or, before it exists, in the nearest directory above
/// it that does, where a check would create it
fn writable(root: &Path) -> Result<(), String> {
    let dir = root
        .ancestors()
        .find(|a| a.exists())
        .ok_or_else(|| format!("no directory above {} exists", root.display()))?;
    if !dir.is_dir() {
        return Err(format!("{} is not a directory", dir.display()));
    }
    let probe = dir.join(format!(".warpspec-doctor-{}", std::process::id()));
    std::fs::OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(&probe)
        .map_err(|e| format!("create a file in {}: {e}", dir.display()))?;
    let _ = std::fs::remove_file(&probe);
    Ok(())
}

fn gpu(cache_root: Option<&Path>, hints: &mut Vec<String>) -> Gpu {
    let none = |error: String| Gpu {
        ok: false,
        backend: GpuKind::None,
        device: None,
        arch: None,
        driver: None,
        nvrtc: None,
        error: Some(error),
    };
    if let Some(b) = crate::backend::no_gpu_env() {
        return none(b.reason);
    }
    #[cfg(all(feature = "metal", target_os = "macos"))]
    {
        let _ = cache_root;
        match crate::metal::detect() {
            Ok(device) => Gpu {
                ok: true,
                backend: GpuKind::Metal,
                device: Some(device),
                arch: None,
                driver: None,
                nvrtc: None,
                error: None,
            },
            Err(b) => {
                hints.push(b.hint);
                none(b.reason)
            }
        }
    }
    #[cfg(all(not(feature = "metal"), target_os = "macos"))]
    {
        let _ = (cache_root, hints);
        none("this warpspec was built without the metal feature".to_string())
    }
    #[cfg(not(target_os = "macos"))]
    {
        use crate::backend::NoGpu;
        let (device, arch) = match crate::backend::probe_gpu() {
            Ok(found) => found,
            Err(NoGpu::Absent(b)) => return none(b.reason),
            Err(NoGpu::Unusable(b)) => {
                hints.push(b.hint);
                return none(b.reason);
            }
        };
        let driver = warpspec_cuda::driver::Driver::load()
            .ok()
            .and_then(|d| d.version().ok())
            .map(|(major, minor)| format!("{major}.{minor}"));
        let nvrtc = cache_root.map(|root| nvrtc(root, &arch, hints));
        Gpu {
            ok: driver.is_some(),
            backend: GpuKind::Cuda,
            device: Some(device),
            arch: Some(arch),
            error: driver
                .is_none()
                .then(|| "the CUDA driver library does not load".to_string()),
            driver,
            nvrtc,
        }
    }
}

#[cfg(not(target_os = "macos"))]
fn nvrtc(root: &Path, arch: &str, hints: &mut Vec<String>) -> Nvrtc {
    use crate::download::Consent;
    match crate::nvrtc_install::find_or_install(root, arch, Consent::Refused, false) {
        Ok(found) => Nvrtc {
            ok: true,
            version: Some(format!(
                "{}.{}",
                found.nvrtc.version.0, found.nvrtc.version.1
            )),
            path: Some(found.nvrtc.path.clone()),
            source: Some(found.nvrtc.source.name()),
            error: None,
        },
        Err(b) => {
            hints.push(
                "no NVRTC for this GPU: run `warpspec install-nvrtc` so models the PTX emitter refuses, and --simulate, run on the GPU".to_string(),
            );
            Nvrtc {
                ok: false,
                version: None,
                path: None,
                source: None,
                error: Some(b.reason),
            }
        }
    }
}

/// The first line `name --version` prints, when it runs
fn tool_version(name: &str) -> Option<String> {
    let o = crate::proc::output(Command::new(name).arg("--version")).ok()?;
    if !o.status.success() {
        return None;
    }
    let text = String::from_utf8_lossy(&o.stdout);
    Some(text.lines().next()?.trim().to_string()).filter(|s| !s.is_empty())
}

pub fn print(r: &Report) {
    let mark = |ok: bool| if ok { "ok  " } else { "FAIL" };
    let opt = |ok: bool| if ok { "ok  " } else { "--  " };
    let path = |p: &Option<PathBuf>| {
        p.as_ref()
            .map_or("unknown path".to_string(), |p| p.display().to_string())
    };
    println!(
        "[ok  ] warpspec {} ({})",
        r.warpspec.version,
        path(&r.warpspec.path)
    );

    let g = &r.generator;
    match &g.error {
        None => println!(
            "[{}] tla-gpu-gen {} ({})",
            mark(g.ok),
            g.version.as_deref().unwrap_or("(version unknown)"),
            path(&g.path)
        ),
        Some(e) => println!("[{}] tla-gpu-gen: {e}", mark(false)),
    }

    let c = &r.cpu;
    let jit = match (&c.cranelift.target, &c.cranelift.error) {
        (Some(t), _) => format!("Cranelift JIT for {t}"),
        (None, e) => format!("no Cranelift JIT ({})", e.as_deref().unwrap_or("unknown")),
    };
    println!(
        "[{}] CPU: {} cores, {}-{}; {jit}",
        opt(c.cranelift.ok),
        c.cores,
        c.arch,
        c.os
    );

    let gpu = &r.gpu;
    match gpu.backend {
        GpuKind::Metal => println!(
            "[ok  ] GPU: Metal, {}",
            gpu.device.as_deref().unwrap_or("unknown device")
        ),
        GpuKind::Cuda => {
            println!(
                "[{}] GPU: NVIDIA {} ({}), CUDA driver {}",
                opt(gpu.ok),
                gpu.device.as_deref().unwrap_or("unknown device"),
                gpu.arch.as_deref().unwrap_or("unknown arch"),
                gpu.driver.as_deref().unwrap_or("not loaded")
            );
            if let Some(n) = &gpu.nvrtc {
                match (&n.version, &n.error) {
                    (Some(v), _) => println!(
                        "[ok  ] NVRTC {v} ({}, {})",
                        n.path.as_deref().unwrap_or("?"),
                        n.source.unwrap_or("?")
                    ),
                    (None, e) => println!("[--  ] NVRTC: {}", e.as_deref().unwrap_or("not found")),
                }
            }
        }
        GpuKind::None => println!(
            "[--  ] GPU: none ({}); checks run on the CPU",
            gpu.error.as_deref().unwrap_or("not found")
        ),
    }

    let rust = &r.rust;
    let found = [rust.cargo.as_deref(), rust.rustc.as_deref()]
        .into_iter()
        .flatten()
        .collect::<Vec<_>>();
    if found.is_empty() {
        println!("[--  ] Rust: not found ({})", rust.note);
    } else {
        println!("[ok  ] Rust: {} ({})", found.join(", "), rust.note);
    }

    let cache = &r.cache;
    match &cache.path {
        Some(p) => println!(
            "[{}] cache: {} ({}, {})",
            mark(cache.writable),
            p.display(),
            if cache.writable {
                "writable"
            } else {
                "not writable"
            },
            if cache.exists {
                human_bytes(cache.bytes)
            } else {
                "not created yet".to_string()
            }
        ),
        None => println!(
            "[FAIL] cache: {}",
            cache.error.as_deref().unwrap_or("no cache directory")
        ),
    }

    for h in &r.hints {
        println!("hint: {h}");
    }
    if r.ok {
        println!("ready: warpspec can check specs on this machine");
    } else {
        println!("not ready: fix the FAIL lines above");
    }
}
