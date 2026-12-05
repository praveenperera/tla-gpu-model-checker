//! What the soundness audit's modules share: a spec written to a temporary directory and the
//! CPU backends each check runs on
#![allow(dead_code)]

use std::path::{Path, PathBuf};

use serde_json::Value;

use crate::harness::{json, run};

/// The CPU backends every audit case runs on
pub const BACKENDS: [&str; 2] = ["jit", "rustc"];

/// A spec's `.tla` and `.cfg` written under `dir` as `name`
pub fn write_spec(dir: &Path, name: &str, tla: &str, cfg: &str) -> (PathBuf, PathBuf) {
    let p = dir.join(format!("{name}.tla"));
    let c = dir.join(format!("{name}.cfg"));
    std::fs::write(&p, tla).expect("write the spec");
    std::fs::write(&c, cfg).expect("write the config");
    (p, c)
}

/// A path as the `&str` the harness's `run` takes
pub fn arg(p: &Path) -> &str {
    p.to_str().expect("a UTF-8 path")
}

/// Checks a full spec across both CPU backends and exact, compact, and spilled storage modes
pub fn check_all_modes(
    dir: &Path,
    name: &str,
    tla: &str,
    cfg: &str,
    mut assert_case: impl FnMut(&str, Option<i32>, &Value),
) {
    let (spec, conf) = write_spec(dir, name, tla, cfg);
    let spill = dir.join(format!("spill-{name}"));
    let spill_s = arg(&spill).to_string();
    let modes: [(&str, &[&str]); 3] = [
        ("exact", &[]),
        ("compact", &["--compact", "16"]),
        (
            "spill",
            &["--compact", "16", "--spill", &spill_s, "--spill-ram", "0"],
        ),
    ];
    for backend in BACKENDS {
        for (label, extra) in modes {
            if label == "spill" {
                // each spilling run starts from an empty directory
                let _ = std::fs::remove_dir_all(&spill);
            }
            let mut args = vec![
                "check",
                arg(&spec),
                arg(&conf),
                "--cpu",
                "--cpu-backend",
                backend,
                "--json",
            ];
            args.extend_from_slice(extra);
            let out = run(&args);
            let v = json(&out);
            let at = format!("{name} {backend} {label}");
            assert_case(&at, out.status.code(), &v);
        }
    }
}
