//! A model that prints but writes no TLC register checks each successor's invariants in the
//! order TLC does, even where the default table fills and grows in the middle of a state's
//! successors, so PrintT output and the first violation match TLC's one worker

use std::path::Path;

use serde_json::Value;

use crate::harness::{counts, json, run};
use crate::support::{BACKENDS, arg, write_spec};

/// 2000 initial states fanning to 8000 more, far past the 4096 slots the default table
/// starts with
fn spec(name: &str, fan: &str, inv: &str) -> String {
    format!(
        "---- MODULE {name} ----
EXTENDS Naturals, TLC
VARIABLES x, y
TypeOK == x \\in 1..2000 /\\ y \\in 0..4
Init == x \\in 1..2000 /\\ y = 0
Fan == y = 0 /\\ PrintT(<<\"fan\", x>>){fan} /\\ y' \\in 1..4 /\\ UNCHANGED x
Stay == y # 0 /\\ UNCHANGED <<x, y>>
Next == Fan \\/ Stay
Inv == PrintT(<<\"inv\", x, y>>){inv}
====
"
    )
}

const CFG: &str = "INIT Init\nNEXT Next\nINVARIANTS TypeOK Inv\n";

/// TLC's prints on one worker: each initial state's invariant, then for each initial state
/// its Fan print followed by the invariants of its four successors
fn tlc_prints() -> Vec<String> {
    let mut out: Vec<String> = (1..=2000).map(|x| format!("<<\"inv\", {x}, 0>>")).collect();
    for x in 1..=2000 {
        out.push(format!("<<\"fan\", {x}>>"));
        out.extend((1..=4).map(|y| format!("<<\"inv\", {x}, {y}>>")));
    }
    out
}

/// The exit code and report of checking `tla` on one worker on `backend` with `extra` flags
fn check(dir: &Path, name: &str, tla: &str, backend: &str, extra: &[&str]) -> (Option<i32>, Value) {
    let (spec, conf) = write_spec(dir, name, tla, CFG);
    let mut args = vec![
        "check",
        arg(&spec),
        arg(&conf),
        "--cpu",
        "--cpu-backend",
        backend,
        "--threads",
        "1",
        "--json",
    ];
    args.extend_from_slice(extra);
    let out = run(&args);
    (out.status.code(), json(&out))
}

fn prints(v: &Value) -> Vec<String> {
    v["prints"]
        .as_array()
        .unwrap_or_else(|| panic!("prints: {v}"))
        .iter()
        .map(|p| p.as_str().expect("a print").to_string())
        .collect()
}

/// TLC (2026.11.28, `-workers 1`): 10000 distinct states, 18000 generated, depth 2, and the
/// 12000 prints of `tlc_prints`, under the default growing table and a fixed one alike
#[test]
fn prints_keep_tlc_order_while_the_table_grows() {
    let dir = tempfile::tempdir().expect("temp dir");
    let tla = spec("PrintLevel", "", "");
    let want = tlc_prints();
    for b in BACKENDS {
        for extra in [&[][..], &["--slots", "1048576"][..]] {
            let (code, v) = check(dir.path(), "PrintLevel", &tla, b, extra);
            assert_eq!(code, Some(0), "{b} {extra:?}: {v}");
            assert_eq!(counts(&v), (10000, 18000, 2), "{b} {extra:?}: {v}");
            let got = prints(&v);
            let first = got.iter().zip(&want).position(|(g, w)| g != w);
            assert_eq!(
                (got.len(), first),
                (want.len(), None),
                "{b} {extra:?}: first difference at {first:?}"
            );
        }
    }
}

/// TLC stops at the state x = 499, y = 3 with exit 12, having printed everything up to that
/// state's invariant and nothing of a later state: the Assert on x = 600 never runs. TLC
/// prints Fan of x = 499 twice more while it rebuilds the trace, which warpspec leaves out
#[test]
fn a_violation_mid_growth_prints_nothing_after_it() {
    let dir = tempfile::tempdir().expect("temp dir");
    let tla = spec(
        "PrintLevelStop",
        " /\\ Assert(x # 600, \"late error\")",
        " /\\ (x # 499 \\/ y # 3)",
    );
    let all = tlc_prints();
    let end = all
        .iter()
        .position(|p| p == "<<\"inv\", 499, 3>>")
        .expect("the violating state's print");
    let want = &all[..=end];
    for b in BACKENDS {
        for extra in [&[][..], &["--slots", "1048576"][..]] {
            let (code, v) = check(dir.path(), "PrintLevelStop", &tla, b, extra);
            assert_eq!(code, Some(12), "{b} {extra:?}: {v}");
            assert_eq!(v["violation"]["property"], "Inv", "{b} {extra:?}: {v}");
            let trace: Vec<&Value> = v["trace"]
                .as_array()
                .unwrap_or_else(|| panic!("a trace: {v}"))
                .iter()
                .map(|s| &s["vars"])
                .collect();
            assert_eq!(trace.len(), 2, "{b} {extra:?}: {v}");
            assert_eq!(trace[1]["x"], 499, "{b} {extra:?}: {v}");
            assert_eq!(trace[1]["y"], 3, "{b} {extra:?}: {v}");
            let got = prints(&v);
            let first = got.iter().zip(want).position(|(g, w)| g != w);
            assert_eq!(
                (got.len(), first),
                (want.len(), None),
                "{b} {extra:?}: first difference at {first:?}"
            );
        }
    }
}
