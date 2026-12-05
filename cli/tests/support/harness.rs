//! What the `warpspec` integration tests share: the checkout, a generator built from it, a
//! runner cache, and the JSON report's fields. Each test crate includes this file and uses
//! only part of it
#![allow(dead_code)]

use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::OnceLock;

use serde_json::Value;

/// The repository root
pub fn repo() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("cli/ sits in the repository root")
        .to_path_buf()
}

/// The workspace's target directory, where the tests keep their generator build and cache
pub fn target() -> PathBuf {
    std::env::var_os("CARGO_TARGET_DIR")
        .map(PathBuf::from)
        .unwrap_or_else(|| repo().join("target"))
}

/// A release `tla-gpu-gen` built from this checkout, in a target directory of its own so the
/// nested cargo never waits on the one running the tests
pub fn generator() -> &'static Path {
    static GEN: OnceLock<PathBuf> = OnceLock::new();
    GEN.get_or_init(|| {
        let dir = target().join("cli-test-gen");
        let status = Command::new(std::env::var_os("CARGO").unwrap_or_else(|| "cargo".into()))
            .args([
                "build",
                "--release",
                "--quiet",
                "-p",
                "tla-gpu-gen",
                "--manifest-path",
            ])
            .arg(repo().join("Cargo.toml"))
            .env("CARGO_TARGET_DIR", &dir)
            .env("CARGO_BUILD_BUILD_DIR", &dir)
            .status()
            .expect("run cargo build for tla-gpu-gen");
        assert!(status.success(), "building tla-gpu-gen failed");
        dir.join("release")
            .join(format!("tla-gpu-gen{}", std::env::consts::EXE_SUFFIX))
    })
}

/// The cache every test shares, so the runner's dependencies compile once per checkout
pub fn cache_dir() -> PathBuf {
    target().join("cli-test-cache")
}

pub fn warpspec(args: &[&str]) -> Command {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_warpspec"));
    cmd.args(args)
        .arg("--cache-dir")
        .arg(cache_dir())
        .env("WARPSPEC_GEN", generator())
        // the shared test cache holds the rustc host target dir and every test's models
        .env("WARPSPEC_CACHE_MAX", "2G")
        .env_remove("WARPSPEC_CACHE_DIR")
        .env_remove("WARPSPEC_CODE_CACHE_MAX")
        .current_dir(repo());
    cmd
}

pub fn run(args: &[&str]) -> Output {
    warpspec(args).output().expect("run warpspec")
}

pub fn stdout(o: &Output) -> String {
    String::from_utf8_lossy(&o.stdout).into_owned()
}

pub fn json(o: &Output) -> Value {
    serde_json::from_str(stdout(o).trim()).unwrap_or_else(|e| {
        panic!(
            "stdout is not one JSON object ({e}): {}\nstderr: {}",
            stdout(o),
            String::from_utf8_lossy(&o.stderr)
        )
    })
}

/// distinct, generated and depth from a JSON report
pub fn counts(v: &Value) -> (u64, u64, u64) {
    let s = &v["stats"];
    (
        s["distinct"].as_u64().expect("distinct"),
        s["generated"].as_u64().expect("generated"),
        s["depth"].as_u64().expect("depth"),
    )
}

/// Plants `path` as a check would leave it in a cache layout (`.../v1/...`): about `bytes` bytes
/// in the format warpspec writes in its area (a JSON object in `inputs/`, `<id>\n<digest>` in
/// `digests/`, whatever `bytes`, the `.wscode` magic in `code/`, PTX text or an ELF cubin in
/// `ptx/` and `cuda/`), with the ownership stamp of the `models/<key>/` or `tmp/<name>/`
/// directory it is in. Outside a layout, as releases before it wrote, it is `bytes` of `a`
pub fn plant_cache_file(path: &Path, bytes: usize) {
    std::fs::create_dir_all(path.parent().unwrap()).unwrap();
    let names: Vec<&str> = path
        .components()
        .filter_map(|c| c.as_os_str().to_str())
        .collect();
    let Some(v1) = names.iter().rposition(|n| *n == "v1") else {
        std::fs::write(path, vec![b'a'; bytes]).unwrap();
        return;
    };
    let rel = &names[v1 + 1..];
    let base = path.ancestors().nth(rel.len()).unwrap().to_path_buf();
    if let [top @ ("models" | "tmp"), entry, _, ..] = rel {
        let (marker, text) = match *top {
            "models" => (".warpspec-model", format!("warpspec-model\n{entry}\n")),
            _ => (".warpspec-scratch", format!("warpspec-scratch\n{entry}\n")),
        };
        let dir = base.join(top).join(entry);
        let marker = dir.join(marker);
        if !marker.exists() {
            std::fs::write(&marker, text).unwrap();
            // a stamp is older than anything in its directory, so it never makes an entry
            // look recently used
            std::fs::File::options()
                .write(true)
                .open(&marker)
                .unwrap()
                .set_modified(std::time::SystemTime::UNIX_EPOCH)
                .unwrap();
        }
    }
    let name = *rel.last().unwrap();
    let pad = |head: &[u8], fill: u8| {
        let mut out = head.to_vec();
        out.resize(bytes.max(head.len()), fill);
        out
    };
    let content = match rel {
        ["inputs", _] => {
            let record = format!(
                "{{\"warpspec_cache\":\"warpspec-inputs-v1\",\"generated\":{{\"digest\":\"{}\",\"notes\":[],\"summary\":null}}}}",
                "0".repeat(64)
            );
            pad(record.as_bytes(), b' ')
        }
        ["digests", _] => {
            let key = name.split(".partial-").next().unwrap();
            format!(
                "warpspec-digest-v1\n{key}{}\n{}\n",
                "0".repeat(64 - key.len()),
                "d".repeat(64)
            )
            .into_bytes()
        }
        ["code", _] if name != "write.lock" => pad(b"WSCODE\0\n", b'a'),
        ["ptx" | "cuda", _] if name.contains(".cubin") => pad(b"WSCUBIN1\x7fELF", b'a'),
        ["ptx" | "cuda", _] => pad(b"// warpspec-ptx-v1\n.version 8.0\n", b' '),
        _ => vec![b'a'; bytes],
    };
    std::fs::write(path, content).unwrap();
}
