//! TLC checks each initial state as Init gives it: its CONSTRAINT (with the CONSTRAINT's
//! prints and errors), then the invariants and the initial PROPERTY conjuncts, and stops at
//! the first that fails. The model once checked every initial state before any check, so an
//! error or a print of a later state came first, and a state the CONSTRAINT pruned was never
//! checked. The generator now settles Init's order itself and leaves out what follows the
//! first failure, on every host

use serde_json::Value;

use crate::harness::{json, run};
use crate::support::{BACKENDS, arg, write_spec};

/// Every search mode TLC's verdict must hold in, with `SPILL` for the spill directory
const MODES: [&[&str]; 6] = [
    &[],
    &["--compact", "16", "--skip-liveness"],
    &[
        "--compact",
        "16",
        "--skip-liveness",
        "--slots",
        "64",
        "--spill-ram",
        "0",
        "--spill",
        "SPILL",
    ],
    &["--dfid", "5", "--skip-liveness"],
    &["--no-trace"],
    &[
        "--simulate",
        "--num-traces",
        "5",
        "--depth",
        "5",
        "--seed",
        "1",
    ],
];

/// `x \in 0..2` checked under `keep`'s CONSTRAINT and `checks`, the cfg's other lines
fn spec(name: &str, keep: &str, defs: &str) -> String {
    format!(
        "---- MODULE {name} ----\nEXTENDS Integers, TLC\nVARIABLE x\nInit == x \\in 0..2\nNext == UNCHANGED x\nKeep == {keep}\n{defs}\n====\n"
    )
}

/// `warpspec check --json` of `tla` on `backend` in `mode`
fn check(name: &str, tla: &str, cfg: &str, backend: &str, mode: &[&str]) -> (Option<i32>, Value) {
    let dir = tempfile::tempdir().expect("a temp dir");
    let (p, c) = write_spec(dir.path(), name, tla, cfg);
    let spill = dir.path().join("spill");
    let mut args = vec![
        "check",
        arg(&p),
        arg(&c),
        "--cpu",
        "--cpu-backend",
        backend,
        "--json",
    ];
    for a in mode {
        args.push(if *a == "SPILL" { arg(&spill) } else { a });
    }
    let out = run(&args);
    (out.status.code(), json(&out))
}

/// The values of x the trace of `v` shows
fn xs(v: &Value) -> Vec<i64> {
    v["trace"]
        .as_array()
        .map(|t| {
            t.iter()
                .map(|s| s["vars"]["x"].as_i64().expect("x"))
                .collect()
        })
        .unwrap_or_default()
}

/// The CONSTRAINT prunes x = 0, which fails B; TLC 2.19 checks it before x = 2's false
/// Assert and reports B with trace x = 0 (exit 12), in every mode and in simulation
#[test]
fn a_pruned_initial_state_is_checked_in_inits_order() {
    let tla = spec(
        "PrunedFirst",
        "CASE x = 0 -> FALSE [] x = 1 -> TRUE [] OTHER -> Assert(FALSE, \"late constraint\")",
        "A == x # 1\nB == x # 0",
    );
    let cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nCONSTRAINT Keep\nINVARIANTS A B\n";
    for b in BACKENDS {
        for mode in MODES {
            let at = format!("{b} {mode:?}");
            let (code, v) = check("PrunedFirst", &tla, cfg, b, mode);
            assert_eq!(code, Some(12), "{at}: {v}");
            assert_eq!(v["violation"]["property"], "B", "{at}: {v}");
            if !mode.contains(&"--no-trace") {
                assert_eq!(xs(&v), [0], "{at}: {v}");
            }
        }
    }
}

/// x = 0 fails the initial PROPERTY Early before x = 1 fails Inv and x = 2's CONSTRAINT
/// fails an Assert: TLC 2.19 reports Early with trace x = 0 (exit 13). Its simulation checks
/// no initial PROPERTY, so it reports Inv with trace x = 1 (exit 12)
#[test]
fn an_initial_property_is_checked_in_inits_order() {
    let tla = spec(
        "InitProperty",
        "IF x = 2 THEN Assert(FALSE, \"late constraint\") ELSE TRUE",
        "Early == x # 0\nInv == x # 1",
    );
    let cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nCONSTRAINT Keep\nPROPERTY Early\nINVARIANT Inv\n";
    for b in BACKENDS {
        for mode in [&[][..], &["--no-trace"][..], MODES[5]] {
            let at = format!("{b} {mode:?}");
            let (code, v) = check("InitProperty", &tla, cfg, b, mode);
            if mode.contains(&"--simulate") {
                assert_eq!(code, Some(12), "{at}: {v}");
                assert_eq!(v["violation"]["property"], "Inv", "{at}: {v}");
                assert_eq!(xs(&v), [1], "{at}: {v}");
            } else {
                assert_eq!(code, Some(13), "{at}: {v}");
                assert_eq!(v["violation"]["kind"], "initial", "{at}: {v}");
                assert_eq!(v["violation"]["property"], "Early", "{at}: {v}");
                if mode.is_empty() {
                    assert_eq!(xs(&v), [0], "{at}: {v}");
                }
            }
        }
    }
}

/// The CONSTRAINT prints x for each initial state; x = 0 fails Inv, so TLC 2.19's search
/// prints `0` alone and reports Inv with trace x = 0 (exit 12), never reaching x = 2's
/// Assert. Its simulation checks x = 0's invariant before the CONSTRAINT and prints nothing,
/// and its `-continue` checks the later states, which the model leaves out, so warpspec
/// refuses both
#[test]
fn an_initial_violation_stops_before_later_prints() {
    let tla = spec(
        "InitEarlyPrint",
        "PrintT(x) /\\ (IF x = 2 THEN Assert(FALSE, \"late constraint\") ELSE TRUE)",
        "Inv == x # 0",
    );
    let cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nCONSTRAINT Keep\nINVARIANT Inv\n";
    for b in BACKENDS {
        for mode in &MODES[..5] {
            let at = format!("{b} {mode:?}");
            let (code, v) = check("InitEarlyPrint", &tla, cfg, b, mode);
            assert_eq!(code, Some(12), "{at}: {v}");
            assert_eq!(v["violation"]["property"], "Inv", "{at}: {v}");
            assert_eq!(v["prints"], serde_json::json!(["0"]), "{at}: {v}");
            if !mode.contains(&"--no-trace") {
                assert_eq!(xs(&v), [0], "{at}: {v}");
            }
        }
        for (mode, flag) in [
            (MODES[5], "--simulate"),
            (&["--continue"][..], "--continue"),
        ] {
            let at = format!("{b} {mode:?}");
            let (code, v) = check("InitEarlyPrint", &tla, cfg, b, mode);
            assert_eq!(code, Some(1), "{at}: {v}");
            assert_eq!(v["error"]["kind"], "generation", "{at}: {v}");
            assert!(
                v["error"]["hint"]
                    .as_str()
                    .is_some_and(|h| h.contains(flag)),
                "{at}: {v}"
            );
            assert_eq!(v["violation"], Value::Null, "{at}: {v}");
            assert_eq!(v["prints"], Value::Array(Vec::new()), "{at}: {v}");
        }
    }
}

/// The CONSTRAINT keeps x = 0 and x = 1, which fail B and A, before x = 2's Assert: TLC
/// 2.19 reports B, the first failure, with trace x = 0 (exit 12), in every mode and in
/// simulation
#[test]
fn a_kept_initial_violation_stops_before_a_later_error() {
    let tla = spec(
        "InitOrderAllKept",
        "IF x = 2 THEN Assert(FALSE, \"late constraint\") ELSE TRUE",
        "A == x # 1\nB == x # 0",
    );
    let cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nCONSTRAINT Keep\nINVARIANTS A B\n";
    for b in BACKENDS {
        for mode in MODES {
            let at = format!("{b} {mode:?}");
            let (code, v) = check("InitOrderAllKept", &tla, cfg, b, mode);
            assert_eq!(code, Some(12), "{at}: {v}");
            assert_eq!(v["violation"]["property"], "B", "{at}: {v}");
            if !mode.contains(&"--no-trace") {
                assert_eq!(xs(&v), [0], "{at}: {v}");
            }
        }
    }
}
