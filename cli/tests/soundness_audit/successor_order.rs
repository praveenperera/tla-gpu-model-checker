//! The order a loop over a runtime domain tries its cases in, which picks the state a VIEW
//! keeps, the trace TLC reports and the first error a search meets. An `\E` whose body forks
//! once walked the whole domain for each branch in turn, where TLC tries every branch at a
//! member before the next member, and an `ENABLED` over `SUBSET` searched the subsets in
//! numeric order, where TLC searches the smallest first; a body that forks now unrolls, and a
//! witness search over a powerset unrolls in TLC's order

use serde_json::{Value, json};

use crate::harness::{counts, json, repo, run};
use crate::support::{BACKENDS, arg};

/// The exit code and report of checking specs/regress/`spec` with `cfg` on `backend`
fn check(spec: &str, cfg: &str, backend: &str) -> (Option<i32>, Value) {
    let tla = repo().join(format!("specs/regress/{spec}.tla"));
    let conf = repo().join(format!("specs/regress/{cfg}.cfg"));
    let out = run(&[
        "check",
        arg(&tla),
        arg(&conf),
        "--cpu",
        "--threads",
        "1",
        "--cpu-backend",
        backend,
        "--json",
    ]);
    (out.status.code(), json(&out))
}

/// TLC reports Unmoved on y = 1, B's successor at member 1, before A's at member 2
/// (results/tlc/regress/member_order_trace-w1.log)
#[test]
fn branches_of_one_member_come_before_the_next_member() {
    for backend in BACKENDS {
        let (code, v) = check("MemberOrder", "MemberOrderTrace", backend);
        assert_eq!(code, Some(12), "{backend}: {v}");
        assert_eq!(v["violation"]["property"], "Unmoved", "{backend}: {v}");
        let ys: Vec<Value> = v["trace"]
            .as_array()
            .unwrap_or_else(|| panic!("a trace: {v}"))
            .iter()
            .map(|s| s["vars"]["y"].clone())
            .collect();
        assert_eq!(ys, [json!(0), json!(1)], "{backend}: {v}");
    }
    // under the VIEW, y = 1 is the view's state, so Inv holds: TLC's 5 states generated, 2
    // distinct, depth 2 (results/tlc/regress/member_order-w1.log); only rustc checks a VIEW
    let (code, v) = check("MemberOrder", "MemberOrder", "rustc");
    assert_eq!(code, Some(0), "{v}");
    assert_eq!(counts(&v), (2, 5, 2), "{v}");
}

/// TLC finds the witness {3} before it tests {1, 2}: 3 states generated, 2 distinct, depth 2
/// (results/tlc/regress/witness_powerset_order-w1.log)
#[test]
fn a_powerset_witness_search_tries_smaller_subsets_first() {
    for backend in BACKENDS {
        let (code, v) = check("WitnessPowersetOrder", "WitnessPowersetOrder", backend);
        assert_eq!(code, Some(0), "{backend}: {v}");
        assert_eq!(counts(&v), (2, 3, 2), "{backend}: {v}");
    }
}
