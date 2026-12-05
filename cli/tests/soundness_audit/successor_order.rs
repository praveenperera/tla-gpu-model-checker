//! The order a loop over a runtime domain tries its cases in, which picks the state a VIEW
//! keeps, the trace TLC reports and the first error a search meets. An `\E` whose body forks
//! once walked the whole domain for each branch in turn, where TLC tries every branch at a
//! member before the next member; a multi-bound `\E` varied the first bound slowest, where TLC
//! varies it fastest; and an `ENABLED` over `SUBSET` searched the subsets in numeric order,
//! where TLC searches the smallest first. A body that forks now unrolls, multi-bound
//! enumeration varies the first bound fastest, and a witness search over a powerset unrolls in
//! TLC's order. An action-level `\A` over a runtime domain walked its members in value order,
//! where TLC takes the first, then the rest last first; it now forks on the first member
//! wherever two members may each fork, an instance can raise an error, or the body stages a
//! runtime effect or register read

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

/// The `(x, y)` of each state of the safety trace in `v`
fn xy_trace(v: &Value) -> Vec<(Value, Value)> {
    v["trace"]
        .as_array()
        .unwrap_or_else(|| panic!("a trace: {v}"))
        .iter()
        .map(|s| (s["vars"]["x"].clone(), s["vars"]["y"].clone()))
        .collect()
}

/// TLC walks `\A i \in 1..n` over a runtime `n` as member 1, then the rest last first (3, 2),
/// so member 3's `y'` forks outside member 2's `x'` and `(x, y) = (1, 0)` comes before
/// `(0, 1)`. BadSum fails at `(1, 0)` (results/tlc/regress/view_forall_order_trace-w1.log);
/// under the VIEW, `(1, 0)` stands for the view `<<1, 1>>`, so its stutter violates P: 8
/// states generated, 4 distinct, depth 2 (results/tlc/regress/view_forall_order-w1.log).
/// TLC gives both under `-fp 0` and `-fp 34`. Value order kept `(0, 1)` there and passed P
#[test]
fn a_runtime_forall_forks_in_tlcs_member_order() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let spill = dir.path().join("spill");
    let spill = spill.to_str().expect("a UTF-8 path");
    let modes: &[&[&str]] = &[
        &[],
        &["--compact", "16"],
        &["--compact", "16", "--spill", spill, "--spill-ram", "256"],
    ];
    for backend in BACKENDS {
        for &mode in modes {
            let at = format!("ViewForallOrderTrace {backend} {mode:?}");
            let (code, v) = check_with("ViewForallOrder", "ViewForallOrderTrace", backend, mode);
            assert_eq!(code, Some(12), "{at}: {v}");
            assert_eq!(v["violation"]["property"], "BadSum", "{at}: {v}");
            assert_eq!(
                xy_trace(&v),
                [(json!(0), json!(0)), (json!(1), json!(0))],
                "{at}: {v}"
            );
        }
    }
    // only rustc checks a VIEW, and liveness spills its graph rather than the search
    let modes: &[&[&str]] = &[&[], &["--spill", spill, "--spill-ram", "256"]];
    for &mode in modes {
        let at = format!("ViewForallOrder rustc {mode:?}");
        let (code, v) = check_with("ViewForallOrder", "ViewForallOrder", "rustc", mode);
        assert_eq!(code, Some(13), "{at}: {v}");
        assert_eq!(v["violation"]["property"], "P", "{at}: {v}");
        assert_eq!(counts(&v), (4, 8, 2), "{at}: {v}");
        let lasso = &v["lasso_trace"];
        let states: Vec<(Value, Value, Value)> = ["stem", "cycle"]
            .iter()
            .flat_map(|k| {
                lasso[k]
                    .as_array()
                    .unwrap_or_else(|| panic!("a lasso trace: {v}"))
                    .clone()
            })
            .map(|s| {
                (
                    s["action"].clone(),
                    s["vars"]["x"].clone(),
                    s["vars"]["y"].clone(),
                )
            })
            .collect();
        assert_eq!(
            states,
            [
                (json!("Initial predicate"), json!(0), json!(0)),
                (json!("Step"), json!(1), json!(0)),
            ],
            "{at}: {v}"
        );
        assert_eq!(lasso["back_to"]["action"], "Stuttering", "{at}: {v}");
    }
    let (code, v) = check("ViewForallOrder", "ViewForallOrder", "jit");
    assert_eq!(code, Some(1), "{v}");
    assert!(
        v["error"]["message"]
            .as_str()
            .is_some_and(|m| m.contains("VIEW")),
        "{v}"
    );
}

/// TLC varies the first bound fastest in a multi-bound action `\E i \in 0..1, j \in 0..1`,
/// so `(x, y) = (1, 0)` is generated before `(0, 1)`. Without VIEW, BadSum fails on `(1, 0)`
/// (results/tlc/regress/view_bounds_trace-w1.log); under VIEW V, `(1, 0)` stands for view
/// `<<1, 1>>`, so its stutter violates P: 8 states generated, 4 distinct, depth 2
/// (results/tlc/regress/view_bounds_order-w1.log)
#[test]
fn multi_bound_action_exists_preserves_tlc_order() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let spill = dir.path().join("spill");
    let spill = spill.to_str().expect("a UTF-8 path");
    let dot = dir.path().join("bounds.dot");
    let dot = dot.to_str().expect("a UTF-8 path");
    let modes: &[&[&str]] = &[
        &[],
        &["--compact", "16"],
        &[
            "--compact",
            "16",
            "--slots",
            "64",
            "--spill",
            spill,
            "--spill-ram",
            "0",
        ],
    ];
    for backend in BACKENDS {
        for &mode in modes {
            let at = format!("ViewBoundsTrace {backend} {mode:?}");
            let (code, v) = check_with("ViewBoundsOrder", "ViewBoundsTrace", backend, mode);
            assert_eq!(code, Some(12), "{at}: {v}");
            assert_eq!(v["violation"]["property"], "BadSum", "{at}: {v}");
            assert_eq!(
                xy_trace(&v),
                [(json!(0), json!(0)), (json!(1), json!(0))],
                "{at}: {v}"
            );
        }
    }
    let view_modes: &[&[&str]] = &[
        &[],
        &["--spill", spill, "--spill-ram", "0"],
        &["--coverage", "--dump-dot", dot],
    ];
    for &mode in view_modes {
        let at = format!("ViewBoundsOrder rustc {mode:?}");
        let (code, v) = check_with("ViewBoundsOrder", "ViewBoundsOrder", "rustc", mode);
        assert_eq!(code, Some(13), "{at}: {v}");
        assert_eq!(v["violation"]["property"], "P", "{at}: {v}");
        assert_eq!(counts(&v), (4, 8, 2), "{at}: {v}");
        let lasso = &v["lasso_trace"];
        let states: Vec<(Value, Value, Value)> = ["stem", "cycle"]
            .iter()
            .flat_map(|k| {
                lasso[k]
                    .as_array()
                    .unwrap_or_else(|| panic!("a lasso trace: {at}: {v}"))
                    .clone()
            })
            .map(|s| {
                (
                    s["action"].clone(),
                    s["vars"]["x"].clone(),
                    s["vars"]["y"].clone(),
                )
            })
            .collect();
        assert_eq!(
            states,
            [
                (json!("Initial predicate"), json!(0), json!(0)),
                (json!("Step"), json!(1), json!(0)),
            ],
            "{at}: {v}"
        );
        assert_eq!(lasso["back_to"]["action"], "Stuttering", "{at}: {v}");
    }
    let (code, v) = check("ViewBoundsOrder", "ViewBoundsOrder", "jit");
    assert_eq!(code, Some(1), "{v}");
    assert!(
        v["error"]["message"]
            .as_str()
            .is_some_and(|m| m.contains("VIEW")),
        "{v}"
    );
}

/// TLC walks `\A i \in 1..n` over a runtime `n` as member 1, then the rest last first (3, 2),
/// so `TLCSet(1, i)` leaves 2 in register 1 rather than 3, and `Inv` fails at `x = 1, n = 3`
/// whether the prime is inside the `\A` (results/tlc/regress/forall_register-w1.log) or after
/// a primeless `\A` (results/tlc/regress/forall_register_before-w1.log, which also prints
/// `1, 3, 2`). Compact and spill refuse `TLCSet`
#[test]
fn a_runtime_forall_with_effects_follows_tlcs_member_order() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let spill = dir.path().join("spill");
    let spill = spill.to_str().expect("a UTF-8 path");
    let refused_modes: &[&[&str]] = &[
        &["--compact", "16"],
        &[
            "--compact",
            "16",
            "--slots",
            "64",
            "--spill",
            spill,
            "--spill-ram",
            "0",
        ],
    ];
    for cfg in ["ForallRegister", "ForallRegisterBefore"] {
        for backend in BACKENDS {
            let at = format!("{cfg} {backend} exact");
            let (code, v) = check("ForallRegister", cfg, backend);
            assert_eq!(code, Some(12), "{at}: {v}");
            assert_eq!(v["violation"]["property"], "Inv", "{at}: {v}");
            let trace: Vec<(Value, Value)> = v["trace"]
                .as_array()
                .unwrap_or_else(|| panic!("a trace: {at}: {v}"))
                .iter()
                .map(|s| (s["vars"]["x"].clone(), s["vars"]["n"].clone()))
                .collect();
            assert_eq!(
                trace,
                [(json!(0), json!(3)), (json!(1), json!(3))],
                "{at}: {v}"
            );
            if cfg == "ForallRegisterBefore" {
                let prints: Vec<&str> = v["prints"]
                    .as_array()
                    .unwrap_or_else(|| panic!("prints: {at}: {v}"))
                    .iter()
                    .filter_map(Value::as_str)
                    .collect();
                assert!(
                    prints.starts_with(&["1", "3", "2"]),
                    "{at}: expected 1, 3, 2 print order: {prints:?}"
                );
            }
            for &mode in refused_modes {
                let at = format!("{cfg} {backend} {mode:?}");
                let (code, v) = check_with("ForallRegister", cfg, backend, mode);
                assert_eq!(code, Some(1), "{at}: {v}");
                assert!(
                    v["error"]["message"]
                        .as_str()
                        .is_some_and(|m| m.contains("TLCSet")),
                    "{at}: {v}"
                );
            }
        }
    }
}
