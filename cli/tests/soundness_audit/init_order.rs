//! Init's states are checked in the order Init generates them, kept and pruned alike, with
//! Init's prints between them, as TLC checks each initial state when it generates it: the run
//! stops at the first that fails, prints nothing Init or an invariant would print after it,
//! and traces that state

use std::path::Path;
use std::process::Command;

use serde_json::Value;

use crate::harness::{cache_dir, counts, generator, json, repo, run, stdout};
use crate::support::{BACKENDS, arg, write_spec};

/// The exit code and report of checking `tla` on one worker on `backend` with `extra` flags
fn check(
    dir: &Path,
    name: &str,
    tla: &str,
    cfg: &str,
    backend: &str,
    extra: &[&str],
) -> (Option<i32>, Value) {
    let (spec, conf) = write_spec(dir, name, tla, cfg);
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

fn xs(v: &Value) -> Vec<i64> {
    v["trace"]
        .as_array()
        .unwrap_or_else(|| panic!("a trace: {v}"))
        .iter()
        .map(|s| s["vars"]["x"].as_i64().expect("x"))
        .collect()
}

/// `x \in 0..n` with `<<"init", x>>` printed as each state is generated, and `invs` below
fn printing(name: &str, n: u32, extra: &str) -> String {
    format!(
        "---- MODULE {name} ----
EXTENDS Integers, TLC
VARIABLE x
Init == x \\in 0..{n} /\\ PrintT(<<\"init\", x>>)
Next == UNCHANGED x
{extra}====
"
    )
}

fn init_prints(xs: &[u32]) -> Vec<String> {
    xs.iter().map(|x| format!("<<\"init\", {x}>>")).collect()
}

/// TLC (2026.11.28, `-workers 1`) prints `<<"init", 0>>` and `<<"init", 1>>`, then stops on the
/// division by zero in Bad at x = 1 with exit 75: Init never generates x = 2, so it never
/// prints it. TLC prints the two lines again as it reevaluates Init to locate the error,
/// which warpspec leaves out
#[test]
fn an_initial_invariant_error_stops_init_prints() {
    let dir = tempfile::tempdir().expect("temp dir");
    let tla = printing(
        "InitPrint",
        2,
        "Bad == IF x = 1 THEN 1 \\div (x - 1) = 1 ELSE TRUE\n",
    );
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Bad\nCHECK_DEADLOCK FALSE\n";
    for b in BACKENDS {
        let (code, v) = check(dir.path(), "InitPrint", &tla, cfg, b, &[]);
        assert_eq!(code, Some(75), "{b}: {v}");
        assert_eq!(v["error"]["invariant"], "Bad", "{b}: {v}");
        assert_eq!(xs(&v), vec![1], "{b}: {v}");
        assert_eq!(prints(&v), init_prints(&[0, 1]), "{b}: {v}");
    }
}

/// TLC prints Init's line for x = 0, 1 and 2, where Inv fails (exit 12), and never generates
/// x = 3; x = 1, which the CONSTRAINT prunes, passes
#[test]
fn an_initial_violation_stops_init_prints() {
    let dir = tempfile::tempdir().expect("temp dir");
    let tla = printing("InitStopPrint", 3, "Small == x # 1\nInv == x # 2\n");
    let cfg = "INIT Init\nNEXT Next\nCONSTRAINT Small\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    for b in BACKENDS {
        let (code, v) = check(dir.path(), "InitStopPrint", &tla, cfg, b, &[]);
        assert_eq!(code, Some(12), "{b}: {v}");
        assert_eq!(v["violation"]["property"], "Inv", "{b}: {v}");
        assert_eq!(xs(&v), vec![2], "{b}: {v}");
        assert_eq!(prints(&v), init_prints(&[0, 1, 2]), "{b}: {v}");
    }
}

/// TLC checks each initial state's invariants before Init generates the next, so Init's
/// prints and the invariant's interleave; 4 generated, 2 distinct, depth 1
#[test]
fn init_prints_interleave_with_initial_invariant_prints() {
    let dir = tempfile::tempdir().expect("temp dir");
    let tla = printing("InitInvPrint", 1, "Inv == PrintT(<<\"inv\", x>>)\n");
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let want = [
        "<<\"init\", 0>>",
        "<<\"inv\", 0>>",
        "<<\"init\", 1>>",
        "<<\"inv\", 1>>",
    ];
    for b in BACKENDS {
        let (code, v) = check(dir.path(), "InitInvPrint", &tla, cfg, b, &[]);
        assert_eq!(code, Some(0), "{b}: {v}");
        assert_eq!(counts(&v), (2, 4, 1), "{b}: {v}");
        assert_eq!(prints(&v), want, "{b}: {v}");
    }
}

/// TLC reports the first initial state that fails, in Init's order, not the lowest
/// invariant: B at x = 0, though A, first in the cfg, fails at x = 1
#[test]
fn the_first_failing_initial_state_in_init_order_is_reported() {
    let dir = tempfile::tempdir().expect("temp dir");
    let tla = "---- MODULE InitOrder ----
EXTENDS Integers
VARIABLE x
Init == x \\in 0..1
Next == UNCHANGED x
A == x # 1
B == x # 0
====
";
    let cfg = "INIT Init\nNEXT Next\nINVARIANTS A B\nCHECK_DEADLOCK FALSE\n";
    for b in BACKENDS {
        for extra in [&[][..], &["--compact", "65536", "--slots", "65536"][..]] {
            let (code, v) = check(dir.path(), "InitOrder", tla, cfg, b, extra);
            assert_eq!(code, Some(12), "{b} {extra:?}: {v}");
            assert_eq!(v["violation"]["property"], "B", "{b} {extra:?}: {v}");
            assert_eq!(xs(&v), vec![0], "{b} {extra:?}: {v}");
        }
    }
}

/// x = 0, which the CONSTRAINT prunes, fails First before kept x = 1 divides by zero in
/// Bad. TLC `-continue` (2026.11.28, `-workers 1`) reports First at x = 0, then stops in Init on
/// Bad with exit 75: 2 generated, 1 distinct, 1 left on the queue, depth 1. Without
/// `-continue` it stops on First at x = 0 (exit 12)
#[test]
fn a_pruned_failure_before_a_kept_error_keeps_init_order() {
    let dir = tempfile::tempdir().expect("temp dir");
    let tla = "---- MODULE MixedInit ----
EXTENDS Integers
VARIABLE x
Init == x \\in 0..3
Next == UNCHANGED x
Small == x \\in {1, 3}
First == x # 0
Bad == IF x = 1 THEN 1 \\div (x - 1) = 1 ELSE TRUE
Late == x # 2
====
";
    let cfg =
        "INIT Init\nNEXT Next\nCONSTRAINT Small\nINVARIANTS First Bad Late\nCHECK_DEADLOCK FALSE\n";
    let (spec, conf) = write_spec(dir.path(), "MixedInit", tla, cfg);
    for b in BACKENDS {
        let (code, v) = check(dir.path(), "MixedInit", tla, cfg, b, &["--continue"]);
        assert_eq!(code, Some(12), "{b} --continue: {v}");
        assert_eq!(counts(&v), (1, 2, 1), "{b} --continue: {v}");
        let found: Vec<(&str, u64, Vec<i64>)> = v["violations"]
            .as_array()
            .unwrap_or_else(|| panic!("violations: {v}"))
            .iter()
            .map(|f| {
                (
                    f["name"].as_str().expect("name"),
                    f["states"].as_u64().expect("states"),
                    xs(f),
                )
            })
            .collect();
        assert_eq!(
            found,
            vec![("First", 1, vec![0]), ("Bad", 1, vec![1])],
            "{b} --continue: {v}"
        );

        let out = Command::new(env!("CARGO_BIN_EXE_warpspec"))
            .args([
                "tlc",
                "-workers",
                "1",
                "-continue",
                "-config",
                arg(&conf),
                arg(&spec),
            ])
            .env("WARPSPEC_CACHE_DIR", cache_dir())
            .env("WARPSPEC_GEN", generator())
            .env("WARPSPEC_NO_GPU", "1")
            .env("WARPSPEC_CPU_BACKEND", b)
            .current_dir(repo())
            .output()
            .expect("run warpspec tlc");
        let text = stdout(&out);
        assert_eq!(out.status.code(), Some(75), "{b} tlc -continue:\n{text}");
        let first = text.find("Error: Invariant First is violated by the initial state:\nx = 0");
        let bad = text.find("Evaluating invariant Bad failed on an initial state");
        assert!(
            first.is_some() && bad.is_some() && first < bad,
            "{b} tlc -continue:\n{text}"
        );
        assert!(
            !text.contains("Invariant Late"),
            "{b} tlc -continue:\n{text}"
        );
        assert!(
            text.contains("2 states generated, 1 distinct states found, 1 states left on queue."),
            "{b} tlc -continue:\n{text}"
        );
        assert!(
            text.contains("The depth of the complete state graph search is 1."),
            "{b} tlc -continue:\n{text}"
        );

        let (code, v) = check(dir.path(), "MixedInit", tla, cfg, b, &[]);
        assert_eq!(code, Some(12), "{b}: {v}");
        assert_eq!(v["violation"]["property"], "First", "{b}: {v}");
        assert_eq!(xs(&v), vec![0], "{b}: {v}");
    }
}

/// x = 1, which the CONSTRAINT prunes, divides by zero in Prop's initial predicate. TLC
/// (2026.11.28, `-workers 1`) stops in Init on the error with exit 75, not on a false property,
/// whether the liveness pass keeps its graph in memory or spills it
#[test]
fn a_pruned_initial_property_error_is_an_evaluation_error() {
    let dir = tempfile::tempdir().expect("temp dir");
    let spill = dir.path().join("spill");
    std::fs::create_dir_all(&spill).expect("spill dir");
    let tla = "---- MODULE PrunedPropError ----
EXTENDS Integers
VARIABLE x
Init == x \\in 0..2
Next == UNCHANGED x
Small == x # 1
Bad == IF x = 1 THEN 1 \\div (x - 1) = 1 ELSE TRUE
Prop == Bad /\\ []<>(x # 1)
====
";
    let cfg = "INIT Init\nNEXT Next\nCONSTRAINT Small\nPROPERTY Prop\nCHECK_DEADLOCK FALSE\n";
    for b in BACKENDS {
        for extra in [&[][..], &["--spill", arg(&spill), "--spill-ram", "0"][..]] {
            let (code, v) = check(dir.path(), "PrunedPropError", tla, cfg, b, extra);
            assert_eq!(code, Some(75), "{b} {extra:?}: {v}");
            assert_eq!(v["error"]["kind"], "evaluation", "{b} {extra:?}: {v}");
            assert_eq!(
                v["error"]["invariant"], "Prop: initial predicate",
                "{b} {extra:?}: {v}"
            );
            assert!(v["violation"].is_null(), "{b} {extra:?}: {v}");
        }
    }
}
