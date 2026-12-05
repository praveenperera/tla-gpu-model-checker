//! `--continue` reports the invariants TLC's `-continue` reports: every invariant an initial
//! state fails, whether the CONSTRAINT keeps or prunes it, and on a later state only the
//! first in the cfg's order that fails. A run without `--continue` stops on the first
//! failure in Init's order alone

use std::path::Path;

use serde_json::Value;

use crate::harness::{json, run};
use crate::support::{BACKENDS, arg, write_spec};

/// x counts 0..3 from `init`; First and Second both fail at x = 1, Third at x = 2, and
/// `small` is the CONSTRAINT, when there is one
fn spec(name: &str, init: &str, small: bool) -> (String, String) {
    let tla = format!(
        "---- MODULE {name} ----
EXTENDS Naturals
VARIABLE x
Init == {init}
Next == x < 3 /\\ x' = x + 1
First == x # 1
Second == x # 1
Third == x # 2
Small == x < 1
====
"
    );
    let constraint = if small { "CONSTRAINT Small\n" } else { "" };
    let cfg = format!(
        "INIT Init\nNEXT Next\n{constraint}INVARIANT First\nINVARIANT Second\nINVARIANT Third\nCHECK_DEADLOCK FALSE\n"
    );
    (tla, cfg)
}

/// Each failure `--continue` lists: its invariant, how many states failed it, the least
/// depth of one and the `x`s of its trace
type Failures = Vec<(String, u64, u64, Vec<i64>)>;

fn check(dir: &Path, name: &str, init: &str, small: bool, backend: &str, extra: &[&str]) -> Value {
    let (tla, cfg) = spec(name, init, small);
    let (spec, conf) = write_spec(dir, name, &tla, &cfg);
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
    assert_eq!(
        out.status.code(),
        Some(12),
        "{name} {backend} {extra:?}: {v}"
    );
    v
}

fn xs(trace: &Value) -> Vec<i64> {
    trace
        .as_array()
        .unwrap_or_else(|| panic!("a trace: {trace}"))
        .iter()
        .map(|s| s["vars"]["x"].as_i64().expect("x"))
        .collect()
}

fn failures(v: &Value) -> Failures {
    v["violations"]
        .as_array()
        .unwrap_or_else(|| panic!("violations: {v}"))
        .iter()
        .map(|f| {
            let n = |k: &str| f[k].as_u64().unwrap_or_else(|| panic!("{k}: {f}"));
            (
                f["name"].as_str().expect("a name").to_string(),
                n("states"),
                n("depth"),
                xs(&f["trace"]),
            )
        })
        .collect()
}

fn f(name: &str, states: u64, depth: u64, trace: &[i64]) -> (String, u64, u64, Vec<i64>) {
    (name.to_string(), states, depth, trace.to_vec())
}

/// TLC 2026.11.28 and 2026.12.01 (`-continue -workers 1`) on each case: the invariants it
/// reports, in order, and the trace a stopping run gives
#[test]
fn continue_reports_what_tlc_continue_reports() {
    let dir = tempfile::tempdir().expect("temp dir");
    let cases: [(&str, &str, bool, Failures, &[i64]); 4] = [
        // a kept successor failing First and Second: First, then Third one level deeper
        (
            "TwoKept",
            "x = 0",
            false,
            vec![f("First", 1, 2, &[0, 1]), f("Third", 1, 3, &[0, 1, 2])],
            &[0, 1],
        ),
        // a pruned successor failing both: First alone
        (
            "TwoPruned",
            "x = 0",
            true,
            vec![f("First", 1, 2, &[0, 1])],
            &[0, 1],
        ),
        // a kept initial state failing both: each, then Third
        (
            "TwoKeptInit",
            "x \\in {0, 1}",
            false,
            vec![
                f("First", 1, 1, &[1]),
                f("Second", 1, 1, &[1]),
                f("Third", 1, 2, &[1, 2]),
            ],
            &[1],
        ),
        // a pruned initial state failing both: each, and First again on the pruned
        // successor x = 1 of x = 0
        (
            "TwoPrunedInit",
            "x \\in {0, 1}",
            true,
            vec![f("First", 2, 1, &[1]), f("Second", 1, 1, &[1])],
            &[1],
        ),
    ];
    for (name, init, small, want, stop) in cases {
        for b in BACKENDS {
            let v = check(dir.path(), name, init, small, b, &["--continue"]);
            assert_eq!(failures(&v), want, "{name} {b}: {v}");
            let v = check(dir.path(), name, init, small, b, &[]);
            assert_eq!(v["violation"]["property"], "First", "{name} {b}: {v}");
            assert_eq!(xs(&v["trace"]), stop, "{name} {b}: {v}");
        }
    }
}
