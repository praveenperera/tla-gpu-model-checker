//! What the soundness audit's modules share: a spec written to a temporary directory and the
//! CPU backends each check runs on, and the tier-0 fixtures checked as TLC reports them
#![allow(dead_code)]

use std::path::{Path, PathBuf};

use serde_json::Value;

use crate::harness::{counts, json, tier0};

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

/// The fixtures of the tier-0 interpreter's review tests, which the audit checks end to end
pub const TIER0_SPECS: &str = "interp/tests/specs";

/// What TLC reports for a fixture, or that warpspec refuses it where TLC overflows its stack or
/// warpspec cannot follow TLC
pub enum Tlc<'a> {
    /// Exit 0 with distinct, generated states and depth
    Passed((u64, u64, u64)),
    /// Exit 12 for the named invariant, with each state's variables
    Violated(&'a str, &'a [Value]),
    /// Exit 151 with TLC's message
    Config(&'a str),
    /// Exit 1, refused before the search
    Refused,
}

/// `warpspec check` of the fixture `module` on `backend`, cold, so the default backend runs
/// tier 0 first
pub fn check_fixture(module: &str, backend: &str) -> (Option<i32>, Value) {
    let (s, c) = (
        format!("{TIER0_SPECS}/{module}.tla"),
        format!("{TIER0_SPECS}/{module}.cfg"),
    );
    let args = [
        "check",
        &s,
        &c,
        "--cpu",
        "--no-cache",
        "--json",
        "--cpu-backend",
        backend,
    ];
    let out = tier0(&args).output().expect("run warpspec");
    (out.status.code(), json(&out))
}

/// Asserts the check of the fixture `module` on `backend` reports `want`, returning the report
pub fn assert_tlc(module: &str, backend: &str, want: &Tlc) -> Value {
    let (code, v) = check_fixture(module, backend);
    let at = format!("{module} under {backend}: {v}");
    let states = || -> Vec<Value> {
        v["trace"]
            .as_array()
            .unwrap_or_else(|| panic!("a trace: {at}"))
            .iter()
            .map(|s| s["vars"].clone())
            .collect()
    };
    match want {
        Tlc::Passed(n) => {
            assert_eq!(code, Some(0), "{at}");
            assert_eq!(counts(&v), *n, "{at}");
        }
        Tlc::Violated(inv, trace) => {
            assert_eq!(code, Some(12), "{at}");
            assert_eq!(v["violation"]["property"], *inv, "{at}");
            assert_eq!(states(), *trace, "{at}");
        }
        Tlc::Config(m) => {
            assert_eq!(code, Some(151), "{at}");
            assert_eq!(v["error"]["message"], *m, "{at}");
        }
        Tlc::Refused => {
            assert_eq!(code, Some(1), "{at}");
            assert_eq!(v["error"]["kind"], "generation", "{at}");
        }
    }
    v
}
