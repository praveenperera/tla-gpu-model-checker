//! Tier 0's values against TLC's (TLC 2026.11.28). A LET value or an action argument kept for
//! one successor was once read by an `ENABLED` nested in the same action, which TLC
//! evaluates afresh, so a deadlock went unreported. `TLCEval` once kept an interval lazy,
//! a state listed an interval TLC keeps as written, and a cold check passed on the compiled
//! tier a spec whose evaluation error tier 0 had found

use serde_json::json;

use crate::support::{Expect, Tlc, assert_every_run, assert_tlc};

#[test]
fn a_nested_enabled_never_reads_a_value_kept_for_its_enclosing_successor() {
    // Test(x') reads its own witness's x', so the ENABLED fails and x = 0 deadlocks
    let deadlock = [json!({ "x": 0 })];
    for module in [
        "NestedEnabledArg",
        "NestedEnabledLet",
        "NestedEnabledLetDirect",
        "NestedEnabledLetPartial",
        "NestedEnabledParamThunk",
        "NestedEnabledPartial",
    ] {
        assert_every_run(module, &[], &Expect::everywhere(Tlc::Deadlock(&deadlock)));
    }
    // an argument the ENABLED reads twice is evaluated once there, printing once
    for backend in ["interp", "auto"] {
        let v = assert_tlc("NestedEnabledReuse", backend, &Tlc::Passed((1, 2, 1)));
        assert_eq!(v["prints"], json!(["<<\"p\", 1>>"]), "{backend}: {v}");
    }
}

#[test]
fn tlc_eval_lists_an_interval_and_a_state_keeps_one_as_written() {
    // TLCEval(1..2) is the set {1, 2}, so x = 0 fails Inv on every run
    let init = [json!({ "x": 0 })];
    assert_every_run(
        "ForceInterval",
        &[],
        &Expect::everywhere(Tlc::Violated("Inv", &init)),
    );
    // TLC shows x = 1..2 as written, and IntervalTrace's two states as intervals
    let cases: &[(&str, &[&str])] = &[
        ("KeepInterval", &["1..2"]),
        ("IntervalTrace", &["1..2", "1..3"]),
    ];
    for &(module, shown) in cases {
        for backend in ["interp", "auto"] {
            let (code, v) = crate::support::check_fixture(module, backend);
            assert_eq!(code, Some(12), "{module} under {backend}: {v}");
            let got: Vec<&str> = v["trace"]
                .as_array()
                .expect("a trace")
                .iter()
                .map(|s| s["tla"]["x"].as_str().expect("x's TLA+ text"))
                .collect();
            assert_eq!(got, shown, "{module} under {backend}: {v}");
        }
    }
}

#[test]
fn a_cold_check_never_passes_a_spec_whose_evaluation_error_tier0_found() {
    // `0 \notin {1, TRUE}` and TLCEval of a set TLC cannot list are TLC's errors (exit 75),
    // which the compiled tier does not raise: tier 0 alone reports them, and a cold check
    // stops rather than report the compiled pass
    for module in ["TypedSetTail", "TlcEvalUnlisted"] {
        let v = assert_tlc(module, "interp", &Tlc::Evaluation);
        assert_eq!(v["tier0"]["outcome"], "checked", "{module}: {v}");
        let v = assert_tlc(module, "auto", &Tlc::Stopped("runner"));
        assert_eq!(v["tier0"]["outcome"], "declined", "{module}: {v}");
    }
}
