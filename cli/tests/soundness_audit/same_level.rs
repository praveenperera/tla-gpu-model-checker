//! An overflow beside a violation: a successor that left the encoding in the level where an
//! invariant failed may fail an invariant TLC checks first. When no wider layout holds that
//! successor, the check once reported the narrow run's invariant and trace, which need not
//! be TLC's; it now stops on the overflow, whatever kept the check from widening

use serde_json::Value;

use crate::harness::{json, run};
use crate::support::{BACKENDS, arg, write_spec};

/// Grow appends a 102nd 10-bit element, 1,027 bits past the 16-word carrier, and breaks A;
/// Mark fits and breaks B. TLC reports A with Grow's trace (exit 12), which no layout lets
/// warpspec reach
const SPEC: &str = "---- MODULE UnresolvedLevel ----
EXTENDS Naturals, Sequences
VARIABLES s, pc
TypeOK == s \\in Seq(0..1023) /\\ pc \\in 0..1
Init == s = [i \\in 1..101 |-> 1023] /\\ pc = 0
Grow == pc = 0 /\\ s' = Append(s, 1023) /\\ UNCHANGED pc
Mark == pc = 0 /\\ pc' = 1 /\\ UNCHANGED s
Next == Grow \\/ Mark
Bound == Len(s) <= 101
A == Len(s) <= 101
B == pc = 0
====
";

const CFG: &str =
    "INIT Init\nNEXT Next\nINVARIANTS TypeOK A B\nCONSTRAINT Bound\nCHECK_DEADLOCK FALSE\n";

#[test]
fn an_overflow_no_layout_holds_beside_a_violation_stops_the_check() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let (tla, cfg) = write_spec(dir.path(), "UnresolvedLevel", SPEC, CFG);
    let spill = dir.path().join("spill");
    let spill = arg(&spill).to_string();
    let modes: [&[&str]; 5] = [
        &[],
        &["--no-auto-widen"],
        &["--compact", "16", "--skip-liveness"],
        &[
            "--compact",
            "16",
            "--slots",
            "64",
            "--spill",
            &spill,
            "--spill-ram",
            "0",
            "--skip-liveness",
        ],
        &["--dfid", "10"],
    ];
    for backend in BACKENDS {
        for (i, mode) in modes.iter().enumerate() {
            let at = format!("{backend} {mode:?}");
            if i == 3 {
                // each spilling run starts from an empty directory
                let _ = std::fs::remove_dir_all(&spill);
            }
            let mut args = vec![
                "check",
                arg(&tla),
                arg(&cfg),
                "--cpu",
                "--cpu-backend",
                backend,
                "--json",
            ];
            args.extend_from_slice(mode);
            let out = run(&args);
            let v = json(&out);
            assert_eq!(out.status.code(), Some(75), "{at}: {v}");
            assert_eq!(v["error"]["kind"], "encoding_overflow", "{at}: {v}");
            assert_eq!(v["error"]["cause"]["kind"], "same_level", "{at}: {v}");
            assert_eq!(v["violation"], Value::Null, "{at}: {v}");
            assert_eq!(v["trace"], Value::Null, "{at}: {v}");
            if i == 1 {
                assert_eq!(v["auto_widen"], Value::Null, "{at}: {v}");
            } else {
                // every flag widened to its limit without holding Grow's successor
                assert!(
                    v["auto_widen"]["refused"]
                        .as_str()
                        .is_some_and(|r| r.contains("already")),
                    "{at}: {v}"
                );
            }
        }
    }
}

/// `x = 0`'s successors in the order `next` lists its actions: `Bad` fails Inv, `Crash`
/// raises `error` before it builds one
fn beside(name: &str, next: &str, error: &str) -> String {
    format!(
        "---- MODULE {name} ----\nEXTENDS Integers, TLC\nVARIABLE x\nInit == x = 0\nBad == x = 0 /\\ x' = 1\nCrash == x = 0 /\\ {error} /\\ x' = 2\nNext == {next}\nInv == x # 1\n====\n"
    )
}

const BESIDE_CFG: &str = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";

/// `warpspec check --json` of `tla`, written as `name`, on `backend` with `mode`
fn check_beside(
    name: &str,
    tla: &str,
    cfg: &str,
    backend: &str,
    mode: &[&str],
) -> (Option<i32>, Value) {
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
        .expect("a trace")
        .iter()
        .map(|s| s["vars"]["x"].as_i64().expect("x"))
        .collect()
}

/// A failed Assert or another error TLC raises fails in every layout, so beside a violation
/// in its level it once widened to no end and stopped as an encoding overflow (exit 75). When
/// the state TLC expands meets the violation first, TLC 2.19 reports Inv (exit 12, trace
/// x = 0, 1), and when it meets the Assert first, the Assert (exit 14, trace x = 0), breadth
/// first and under `-dfid` alike
#[test]
fn an_error_beside_a_violation_is_settled_in_the_order_tlc_meets_them() {
    let assert = "Assert(FALSE, \"boom\")";
    let cases = [
        ("BC", beside("BC", "Bad \\/ Crash", assert), 12, None),
        (
            "BE",
            beside("BE", "Bad \\/ Crash", "1 \\div 0 = 1"),
            12,
            None,
        ),
        (
            "CB",
            beside("CB", "Crash \\/ Bad", assert),
            14,
            Some("assert"),
        ),
    ];
    let modes: [&[&str]; 4] = [
        &[],
        &["--compact", "16"],
        &[
            "--compact",
            "16",
            "--slots",
            "64",
            "--spill",
            "SPILL",
            "--spill-ram",
            "0",
        ],
        &["--dfid", "5"],
    ];
    for b in BACKENDS {
        for (name, tla, code, error) in &cases {
            for mode in modes {
                let at = format!("{name} {b} {mode:?}");
                let (got, v) = check_beside(name, tla, BESIDE_CFG, b, mode);
                assert_eq!(got, Some(*code), "{at}: {v}");
                assert_eq!(v["auto_widen"], Value::Null, "{at}: {v}");
                match error {
                    None => {
                        assert_eq!(v["violation"]["property"], "Inv", "{at}: {v}");
                        assert_eq!(xs(&v), [0, 1], "{at}: {v}");
                    }
                    Some(kind) => {
                        assert_eq!(v["error"]["kind"], *kind, "{at}: {v}");
                        assert_eq!(v["error"]["action"], "Crash", "{at}: {v}");
                        assert_eq!(xs(&v), [0], "{at}: {v}");
                    }
                }
            }
        }
    }
}

/// x = 0 meets Bad's violation first and x = 5 Crash's Assert, so which TLC reports depends
/// on the order it expands them in (TLC 2.19 reports Inv, exit 12): no layout settles it, so
/// the check stops on the overflow
#[test]
fn states_that_meet_an_error_and_a_violation_in_either_order_stop_the_check() {
    let tla = "---- MODULE MX ----\nEXTENDS Integers, TLC\nVARIABLE x\nInit == x \\in {0, 5}\nBad == x \\in {0, 5} /\\ x' = x + 1\nCrash == x \\in {0, 5} /\\ Assert(x # 5, \"boom\") /\\ x' = 9\nNext == IF x = 0 THEN Bad \\/ Crash ELSE Crash \\/ Bad\nInv == x \\notin {1, 6}\n====\n";
    for b in BACKENDS {
        for mode in [
            &["--no-auto-widen"][..],
            &["--compact", "16", "--no-auto-widen"][..],
        ] {
            let at = format!("{b} {mode:?}");
            let (code, v) = check_beside("MX", tla, BESIDE_CFG, b, mode);
            assert_eq!(code, Some(75), "{at}: {v}");
            assert_eq!(v["error"]["kind"], "encoding_overflow", "{at}: {v}");
            assert_eq!(v["error"]["cause"]["kind"], "same_level", "{at}: {v}");
            assert_eq!(v["trace"], Value::Null, "{at}: {v}");
        }
    }
}
