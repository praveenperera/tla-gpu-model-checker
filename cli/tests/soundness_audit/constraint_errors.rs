//! An error evaluating the CONSTRAINT on an initial state: TLC checks each initial state as
//! Init finds it, so the error stops computing the initial states (exit 75), after an earlier
//! state's invariant violation where there is one (exit 12). The generator once refused it as
//! an internal error (exit 1)

use serde_json::Value;
use tempfile::tempdir;

use crate::harness::{json, run};
use crate::support::{BACKENDS, arg, write_spec};

/// `Con` divides by zero at x = 1
fn spec(name: &str, init: &str) -> String {
    format!(
        "---- MODULE {name} ----\nEXTENDS Naturals, TLC\nVARIABLE x\nInit == x \\in {init}\nNext == x < 2 /\\ x' = x + 1\nInv == x # 0\nCon == 1 \\div (x - 1) # 7\n====\n"
    )
}

const CFG: &str = "INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTRAINT Con\nCHECK_DEADLOCK FALSE\n";

fn check(name: &str, init: &str, backend: &str) -> (Option<i32>, Value) {
    let dir = tempdir().unwrap();
    let (p, c) = write_spec(dir.path(), name, &spec(name, init), CFG);
    let out = run(&[
        "check",
        arg(&p),
        arg(&c),
        "--cpu",
        "--cpu-backend",
        backend,
        "--json",
    ]);
    (out.status.code(), json(&out))
}

/// TLC 2.19 on `Init == x \in {1, 2}` stops on the division by zero (exit 75) before any state
#[test]
fn a_constraint_error_on_the_first_initial_state_stops_init() {
    for b in BACKENDS {
        let (code, v) = check("CN2", "{1, 2}", b);
        assert_eq!(code, Some(75), "{b}: {v}");
        assert_eq!(v["error"]["kind"], "init_evaluation", "{b}: {v}");
        let message = v["error"]["message"].as_str().expect("a message");
        assert!(
            message.starts_with("Error: Evaluating Init failed: ")
                && message.contains("division by zero"),
            "{b}: {message}"
        );
    }
}

/// TLC 2.19 on `Init == x \in {0, 1}` checks x = 0 before the CONSTRAINT fails on x = 1, so it
/// reports `Inv` violated by the initial state x = 0 (exit 12)
#[test]
fn a_constraint_error_after_a_violating_initial_state_reports_the_violation() {
    for b in BACKENDS {
        let (code, v) = check("CN1", "{0, 1}", b);
        assert_eq!(code, Some(12), "{b}: {v}");
        assert_eq!(v["violation"]["property"], "Inv", "{b}: {v}");
        let trace = v["trace"].as_array().expect("a trace");
        assert_eq!(trace.len(), 1, "{b}: {v}");
        assert_eq!(trace[0]["vars"]["x"], 0, "{b}: {v}");
    }
}
