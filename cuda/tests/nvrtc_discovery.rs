//! Loading NVRTC with the builtins library it opens when it compiles: a stand-in NVRTC built
//! with this machine's C compiler shows the builtins must sit beside it (or on the loader's
//! path), and a real NVRTC, when one is installed, compiles after being loaded from a
//! directory of its own with its builtins beside it

#![cfg(unix)]

use std::path::{Path, PathBuf};
use std::process::Command;

use warpspec_cuda::compile::options;
use warpspec_cuda::nvrtc::{Nvrtc, NvrtcError, Opened, Source, builtins_name};

/// Builds `src` into the shared library `out` with `cc`, or None when there is no `cc`
fn build(src: &str, dir: &Path, out: &Path) -> Option<()> {
    let c = dir.join("src.c");
    std::fs::write(&c, src).unwrap();
    let st = Command::new("cc")
        .args(["-shared", "-fPIC", "-o"])
        .arg(out)
        .arg(&c)
        .status()
        .ok()?;
    assert!(st.success(), "cc failed");
    Some(())
}

/// A stand-in NVRTC whose `nvrtcVersion` reports 77.3, a version no real NVRTC has, so no
/// real builtins library can answer for it
const FAKE: &str =
    "int nvrtcVersion(int *major, int *minor) { *major = 77; *minor = 3; return 0; }\n";

#[test]
fn a_library_needs_its_builtins_beside_it() {
    let dir = tempfile::tempdir().unwrap();
    let lib = dir.path().join("libnvrtc.so.13");
    if build(FAKE, dir.path(), &lib).is_none() {
        eprintln!("skipped: no cc on this machine");
        return;
    }
    let name = builtins_name(77, 3);
    assert_eq!(name, "libnvrtc-builtins.so.77.3");

    let err = Nvrtc::open(&lib, Source::Managed).expect_err("no builtins yet");
    let Opened::Failed(why) = err else {
        panic!("{err:?}")
    };
    assert!(
        why.contains("NVRTC 77.3 loaded, but not its builtins libnvrtc-builtins.so.77.3"),
        "{why}"
    );

    build(
        "int builtins_stand_in(void) { return 1; }\n",
        dir.path(),
        &dir.path().join(&name),
    )
    .unwrap();
    let n = Nvrtc::open(&lib, Source::Managed).expect("the builtins are beside it now");
    assert_eq!(n.version, (77, 3));
    assert_eq!(n.source, Source::Managed);
    assert_eq!(n.path, lib.display().to_string());
    assert_eq!(n.builtins, dir.path().join(&name).display().to_string());

    // a library without nvrtcVersion is not an NVRTC, which stops discovery
    let other = dir.path().join("libother.so");
    build(
        "int something_else(void) { return 0; }\n",
        dir.path(),
        &other,
    )
    .unwrap();
    match Nvrtc::open(&other, Source::Python) {
        Err(Opened::Broken(NvrtcError::Symbol(s))) => assert_eq!(s, "nvrtcVersion"),
        r => panic!("{r:?}"),
    }
}

/// The NVRTC installed on this machine, loaded through links in a directory of its own, takes
/// the builtins linked beside it and compiles a kernel; skipped without an NVRTC at a path
#[test]
fn an_installed_nvrtc_compiles_from_a_directory_of_its_own() {
    let found = match Nvrtc::load() {
        Ok(n) => n,
        Err(e @ NvrtcError::Missing { .. }) => {
            eprintln!("skipped: {e}");
            return;
        }
        Err(e) => panic!("{e}"),
    };
    let lib = PathBuf::from(&found.path);
    let name = builtins_name(found.version.0, found.version.1);
    let Some(builtins) = lib.parent().map(|d| d.join(&name)).filter(|p| p.is_file()) else {
        eprintln!("skipped: NVRTC {} has no {name} beside it", found.path);
        return;
    };
    let dir = tempfile::tempdir().unwrap();
    let file = lib.file_name().unwrap();
    std::os::unix::fs::symlink(&lib, dir.path().join(file)).unwrap();
    std::os::unix::fs::symlink(&builtins, dir.path().join(&name)).unwrap();

    let n = Nvrtc::open(&dir.path().join(file), Source::Managed).unwrap();
    assert_eq!(n.version, found.version);
    assert_eq!(n.builtins, dir.path().join(&name).display().to_string());
    let archs = n.supported_archs().unwrap();
    let arch = format!("sm_{}", archs.last().unwrap());
    let out = n
        .compile(
            "extern \"C\" __global__ void bump(unsigned *x) { x[threadIdx.x] += 1; }\n",
            "bump.cu",
            &options(&arch),
        )
        .unwrap();
    assert!(out.cubin.is_some_and(|c| c.starts_with(b"\x7fELF")));
}
