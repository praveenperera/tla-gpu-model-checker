//! Liveness under a VIEW on the graph of views: TLC evaluates a PROPERTY's state predicates
//! only on the states it explores and tests its tableaux on each successor Next generates, and
//! a tableau node first reached at a view TLC has explored it expands from the successor that
//! reached it. The check once evaluated every atom on each successor, raising an error TLC
//! never raises, and expanded such a node from the view's state, reporting a violation TLC
//! does not; it now evaluates the tableau's atoms alone there and refuses the late node. A
//! lasso replayed from a view's other state could fail to close, leaving a violation with no
//! counterexample; it now keeps to steps that reach the states the views stand for. Only the
//! rustc runner checks a VIEW; the JIT refuses it

use serde_json::Value;

use crate::harness::{counts, json, repo, run};
use crate::support::{BACKENDS, arg};

/// The exit code and report of checking specs/regress/`spec` with `cfg` on `backend`, with
/// `extra` arguments
fn check(spec: &str, cfg: &str, backend: &str, extra: &[&str]) -> (Option<i32>, Value) {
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

/// Each check's modes: exact, a spilled liveness graph, and the labeled search
/// `--coverage --dump-dot` runs
fn modes(dir: &std::path::Path) -> Vec<Vec<String>> {
    let s = |xs: &[&str]| xs.iter().map(|x| x.to_string()).collect::<Vec<_>>();
    let spill = dir
        .join("spill")
        .to_str()
        .expect("a UTF-8 path")
        .to_string();
    let dot = dir
        .join("graph.dot")
        .to_str()
        .expect("a UTF-8 path")
        .to_string();
    vec![
        s(&[]),
        s(&["--spill", &spill, "--spill-ram", "256"]),
        s(&["--coverage", "--dump-dot", &dot]),
    ]
}

/// TLC: 2 states generated, 1 distinct, depth 1, for both properties and RecurringSafe
/// alone (results/tlc/regress/view_mixed_atoms-w1.log)
#[test]
fn a_successor_its_view_stands_for_raises_no_other_atoms_error() {
    let dir = tempfile::tempdir().expect("a temp dir");
    for cfg in ["ViewMixedAtoms", "ViewMixedAtomsRecurring"] {
        for backend in BACKENDS {
            for mode in modes(dir.path()) {
                let mode: Vec<&str> = mode.iter().map(String::as_str).collect();
                let (code, v) = check("ViewMixedAtoms", cfg, backend, &mode);
                let at = format!("{cfg} {backend} {mode:?}");
                if backend == "jit" {
                    assert_eq!(code, Some(1), "{at}: {v}");
                    assert!(
                        v["error"]["message"]
                            .as_str()
                            .is_some_and(|m| m.contains("VIEW")),
                        "{at}: {v}"
                    );
                    continue;
                }
                assert_eq!(code, Some(0), "{at}: {v}");
                assert_eq!(counts(&v), (1, 2, 1), "{at}: {v}");
            }
        }
    }
}

/// TLC: Response holds, 2 states generated, 1 distinct, depth 1
/// (results/tlc/regress/view_late_pair-w1.log); the check reports no violation, and refuses
/// the node it cannot expand as TLC does
#[test]
fn a_tableau_node_reached_late_at_another_state_of_its_view_is_refused() {
    let dir = tempfile::tempdir().expect("a temp dir");
    for backend in BACKENDS {
        for mode in modes(dir.path()) {
            let mode: Vec<&str> = mode.iter().map(String::as_str).collect();
            let (code, v) = check("ViewLatePair", "ViewLatePair", backend, &mode);
            let at = format!("{backend} {mode:?}");
            assert_eq!(code, Some(1), "{at}: {v}");
            assert_ne!(v["result"], "violation", "{at}: {v}");
            let message = v["error"]["message"].as_str().unwrap_or_default();
            assert!(message.contains("VIEW"), "{at}: {v}");
            if backend == "rustc" {
                assert!(message.contains("Response's tableau"), "{at}: {v}");
            }
        }
    }
}

/// On ViewEdgeOrder / ViewEdgeOrderFirst (and ViewEdge), TLC with 1 worker flips its verdict
/// between `-fp 0` and `-fp 34` because two edges from one state reach the same (view,
/// tableau) node with different action atoms, so whichever edge TLC's fingerprint order keeps
/// decides fairness. Refused across exact, spilled, and labeled searches on both CPU backends
#[test]
fn same_view_edges_with_differing_action_atoms_are_refused() {
    let dir = tempfile::tempdir().expect("a temp dir");
    for (spec, cfg, prop) in [
        ("ViewEdgeOrder", "ViewEdgeOrder", "Live"),
        ("ViewEdgeOrder", "ViewEdgeOrderFirst", "Live"),
        ("ViewEdge", "ViewEdge", "ReachesTwo"),
    ] {
        for backend in BACKENDS {
            for mode in modes(dir.path()) {
                let mode: Vec<&str> = mode.iter().map(String::as_str).collect();
                let (code, v) = check(spec, cfg, backend, &mode);
                let at = format!("{cfg} {backend} {mode:?}");
                assert_eq!(code, Some(1), "{at}: {v}");
                assert_ne!(v["result"], "violation", "{at}: {v}");
                let message = v["error"]["message"].as_str().unwrap_or_default();
                assert!(message.contains("VIEW"), "{at}: {v}");
                if backend == "rustc" {
                    assert!(message.contains("different action atoms"), "{at}: {v}");
                    assert!(message.contains(prop), "{at}: {v}");
                }
            }
        }
    }
}

/// TLC enters the cycle of views 1 and 2 through x = 2, the state view 2 stands for, and
/// prints `0 -> 2 -> 1`, back to state 2 by AtoB's step to x = 3: 5 states generated, 3
/// distinct, depth 2, under `-fp 0` and `-fp 34` (results/tlc/regress/view_lasso-w1.log). A
/// lasso entered at view 1 replays its step to x = 3, which cannot close the cycle, so the
/// check once reported the violation with no counterexample
#[test]
fn a_view_lasso_replays_through_the_states_its_views_stand_for() {
    let dir = tempfile::tempdir().expect("a temp dir");
    for mode in modes(dir.path()) {
        let mode: Vec<&str> = mode.iter().map(String::as_str).collect();
        let (code, v) = check("ViewLasso", "ViewLasso", "rustc", &mode);
        let at = format!("{mode:?}");
        assert_eq!(code, Some(13), "{at}: {v}");
        assert_eq!(v["violation"]["property"], "P", "{at}: {v}");
        assert_eq!(counts(&v), (3, 5, 2), "{at}: {v}");
        let lasso = &v["lasso_trace"];
        let states: Vec<(Value, Value)> = ["stem", "cycle"]
            .iter()
            .flat_map(|k| {
                lasso[k]
                    .as_array()
                    .unwrap_or_else(|| panic!("a lasso trace: {at}: {v}"))
                    .clone()
            })
            .map(|s| (s["action"].clone(), s["vars"]["x"].clone()))
            .collect();
        assert_eq!(
            states,
            [
                (Value::from("Initial predicate"), Value::from(0)),
                (Value::from("ToB"), Value::from(2)),
                (Value::from("BtoA"), Value::from(1)),
            ],
            "{at}: {v}"
        );
        assert_eq!(lasso["stem"].as_array().map(Vec::len), Some(1), "{at}: {v}");
        assert_eq!(lasso["back_to"]["state"], 2, "{at}: {v}");
        assert_eq!(lasso["back_to"]["action"], "AtoB", "{at}: {v}");
    }
    let (code, v) = check("ViewLasso", "ViewLasso", "jit", &[]);
    assert_eq!(code, Some(1), "{v}");
    assert!(
        v["error"]["message"]
            .as_str()
            .is_some_and(|m| m.contains("VIEW")),
        "{v}"
    );
}
