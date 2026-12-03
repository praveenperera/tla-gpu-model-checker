//! Compiling a model's whole program (prelude, model, kernels) with NVRTC, and caching what
//! NVRTC made on disk, so a second check of the same model loads its kernels without
//! compiling. The cache key covers everything that changes the output: the source, the
//! target, the options and NVRTC's own version

use std::fmt;
use std::path::Path;
use std::time::Instant;

use sha2::{Digest, Sha256};

use crate::Model;
use crate::nvrtc::{Nvrtc, NvrtcError};

/// A model's kernels, compiled or read from the cache
#[derive(Clone, Debug)]
pub struct Kernels {
    /// The target they were compiled for, such as `sm_120`
    pub arch: String,
    /// The machine code for `arch`, which the driver loads without compiling again
    pub cubin: Option<Vec<u8>>,
    /// The PTX, which the driver compiles for the GPU it runs on
    pub ptx: Option<String>,
    /// The cache key: a hash of everything that went into the compile
    pub key: String,
    /// Whether they came from the cache
    pub cached: bool,
    /// Seconds spent compiling, or reading the cache
    pub compile_s: f64,
    /// NVRTC's version, as `major.minor`
    pub nvrtc: String,
}

/// Why a model's kernels could not be had
#[derive(Debug)]
pub enum CompileError {
    /// The program did not compile; NVRTC's log says why
    Compile { log: String },
    /// No NVRTC, or an NVRTC call failed outside compilation
    Nvrtc(NvrtcError),
}

impl fmt::Display for CompileError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Compile { log } => write!(f, "NVRTC could not compile the model:\n{log}"),
            Self::Nvrtc(e) => write!(f, "{e}"),
        }
    }
}

impl std::error::Error for CompileError {}

/// NVRTC's options for `arch`
pub fn options(arch: &str) -> Vec<String> {
    let mut o = vec![
        format!("--gpu-architecture={arch}"),
        "-std=c++17".to_string(),
    ];
    // the lowering uses __int128 for values wider than 64 bits; NVRTC accepts it only when
    // asked, and only where the host's C++ has it
    if !cfg!(windows) {
        o.push("--device-int128".to_string());
    }
    o
}

/// The kernels of `model` for `arch` (such as `sm_120`): from `cache`, a directory, when it
/// holds them, else compiled with NVRTC and stored there
pub fn compile(model: &Model, arch: &str, cache: Option<&Path>) -> Result<Kernels, CompileError> {
    let start = Instant::now();
    let nvrtc = Nvrtc::load().map_err(CompileError::Nvrtc)?;
    let version = format!("{}.{}", nvrtc.version.0, nvrtc.version.1);
    let src = model.source();
    let opts = options(arch);
    let key = {
        let mut h = Sha256::new();
        for part in [version.as_str(), arch, &opts.join(" "), &src] {
            h.update((part.len() as u64).to_le_bytes());
            h.update(part.as_bytes());
        }
        let d = h.finalize();
        d.iter()
            .take(10)
            .map(|b| format!("{b:02x}"))
            .collect::<String>()
    };

    if let Some(dir) = cache
        && let Some((cubin, ptx)) = read_cached(dir, &key)
    {
        return Ok(Kernels {
            arch: arch.to_string(),
            cubin,
            ptx,
            key,
            cached: true,
            compile_s: start.elapsed().as_secs_f64(),
            nvrtc: version,
        });
    }

    let out = nvrtc
        .compile(&src, &format!("{}.cu", model.meta.name), &opts)
        .map_err(|e| match e {
            NvrtcError::Compile { log } => CompileError::Compile { log },
            e => CompileError::Nvrtc(e),
        })?;
    if let Some(dir) = cache {
        // a cache that cannot be written costs the next check a compile, nothing more
        let _ = write_cached(dir, &key, out.cubin.as_deref(), out.ptx.as_deref());
    }
    Ok(Kernels {
        arch: arch.to_string(),
        cubin: out.cubin,
        ptx: out.ptx,
        key,
        cached: false,
        compile_s: start.elapsed().as_secs_f64(),
        nvrtc: version,
    })
}

type Cached = (Option<Vec<u8>>, Option<String>);

/// The cached CUBIN and PTX under `key`, when there is at least one
fn read_cached(dir: &Path, key: &str) -> Option<Cached> {
    let cubin = std::fs::read(dir.join(format!("{key}.cubin"))).ok();
    let ptx = std::fs::read_to_string(dir.join(format!("{key}.ptx"))).ok();
    (cubin.is_some() || ptx.is_some()).then_some((cubin, ptx))
}

/// Stores what NVRTC made under `key`; each file goes in under a temporary name and is
/// renamed into place, so a concurrent check never reads half a file
fn write_cached(
    dir: &Path,
    key: &str,
    cubin: Option<&[u8]>,
    ptx: Option<&str>,
) -> std::io::Result<()> {
    std::fs::create_dir_all(dir)?;
    let put = |ext: &str, bytes: &[u8]| -> std::io::Result<()> {
        let tmp = dir.join(format!("{key}.{ext}.{}.tmp", std::process::id()));
        std::fs::write(&tmp, bytes)?;
        std::fs::rename(&tmp, dir.join(format!("{key}.{ext}")))
    };
    if let Some(c) = cubin {
        put("cubin", c)?;
    }
    if let Some(p) = ptx {
        put("ptx", p.as_bytes())?;
    }
    Ok(())
}
