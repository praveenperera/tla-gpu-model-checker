//! The order a loop over a runtime domain tries its cases in, which picks the state a VIEW
//! keeps, the trace TLC reports and the first error a search meets. An `\E` whose body forks
//! once walked the whole domain for each branch in turn, where TLC tries every branch at a
//! member before the next member, and an `ENABLED` over `SUBSET` searched the subsets in
//! numeric order, where TLC searches the smallest first; a body that forks now unrolls, and a
//! witness search over a powerset unrolls in TLC's order

use serde_json::{Value, json};

use crate::harness::{counts, json, repo, run};
use crate::support::{BACKENDS, arg};

/// The exit code and report of checking specs/regress/`spec` with `cfg` on `backend`, with
/// `extra` arguments
fn check_with(spec: &str, cfg: &str, backend: &str, extra: &[&str]) -> (Option<i32>, Value) {
    let tla = repo().join(format!("specs/regress/{spec}.tla"));
    let conf = repo().join(format!("specs/regress/{cfg}.cfg"));
    let mut args = vec![
        "check",
        arg(&tla),
        arg(&conf),
        "--cpu",
        "--threads",
        "1",
        "--cpu-backend",
        backend,
        "--json",
    ];
    args.extend_from_slice(extra);
    let out = run(&args);
    (out.status.code(), json(&out))
}

/// The exit code and report of checking specs/regress/`spec` with `cfg` on `backend`
fn check(spec: &str, cfg: &str, backend: &str) -> (Option<i32>, Value) {
    check_with(spec, cfg, backend, &[])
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

/// A branching conjunct after an `\E` over a 257-member runtime set must still try its
/// branches per member before advancing to the next member: TLC exits 12 on `(0, 0) -> (1, 1)`
/// without VIEW, and exits 0 with 3 generated, 2 distinct, depth 2 under VIEW
#[test]
fn branching_conjunct_after_member_loop_preserves_tlc_order() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let spill = dir.path().join("spill");
    let spill = spill.to_str().expect("a UTF-8 path");
    let modes: &[&[&str]] = &[
        &[],
        &["--compact", "16"],
        &["--compact", "16", "--spill", spill, "--spill-ram", "1024"],
    ];
    for backend in BACKENDS {
        for &mode in modes {
            let at = format!("MemberSuffix {backend} {mode:?}");
            let (code, v) = check_with("MemberSuffix", "MemberSuffix", backend, mode);
            assert_eq!(code, Some(12), "{at}: {v}");
            assert_eq!(v["violation"]["property"], "Inv", "{at}: {v}");
            let xy: Vec<(Value, Value)> = v["trace"]
                .as_array()
                .unwrap_or_else(|| panic!("a trace: {v}"))
                .iter()
                .map(|s| (s["vars"]["x"].clone(), s["vars"]["y"].clone()))
                .collect();
            assert_eq!(
                xy,
                [(json!(0), json!(0)), (json!(1), json!(1))],
                "{at}: {v}"
            );
        }
    }
    // under VIEW V, (1, 1) arrives before (2, 2), so view 1 keeps y = 1 and Inv holds;
    // compact, safety spill, and the JIT refuse VIEW
    for backend in BACKENDS {
        for &mode in modes {
            let at = format!("MemberSuffixView {backend} {mode:?}");
            let (code, v) = check_with("MemberSuffixView", "MemberSuffixView", backend, mode);
            if backend == "rustc" && mode.is_empty() {
                assert_eq!(code, Some(0), "{at}: {v}");
                assert_eq!(counts(&v), (2, 3, 2), "{at}: {v}");
            } else {
                assert_eq!(code, Some(1), "{at}: {v}");
                assert!(
                    v["error"]["message"]
                        .as_str()
                        .is_some_and(|m| m.contains("VIEW")),
                    "{at}: {v}"
                );
            }
        }
    }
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
