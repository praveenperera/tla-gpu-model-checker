//! A state TLC cannot fingerprint: a set whose members TLC's order cannot compare, such as
//! `{1, TRUE}`, stops TLC with an error where a successor the search keeps holds it, and
//! stops it computing the initial states where an initial state does

use crate::support::{Verdict, assert_verdict};

/// The module `M` with `vars`, `init` and `next`
fn spec(vars: &str, init: &str, next: &str) -> String {
    format!(
        "---- MODULE M ----\nEXTENDS Integers, TLC, Sequences\nVARIABLE {vars}\nInit == {init}\nNext == {next}\n====\n"
    )
}

const CFG: &str = "INIT Init\nNEXT Next\n";

/// TLC: a successor holding `{1, TRUE}` fails to fingerprint (exit 75), whether the set is
/// written out or chosen as the state reads
#[test]
fn a_successor_holding_an_unordered_set_is_an_error() {
    assert_verdict(
        "literal",
        &spec("x", "x = {}", "x' = {1, TRUE}"),
        CFG,
        &[],
        Verdict::Error(75),
    );
    assert_verdict(
        "chosen",
        &spec(
            "x, s",
            "x = 0 /\\ s = {}",
            "x' = 1 /\\ s' = IF x = 0 THEN {1, TRUE} ELSE {}",
        ),
        CFG,
        &[],
        Verdict::Error(75),
    );
}

/// TLC: an initial state holding `{1, TRUE}` throws while it computes the initial states
/// (exit 255), which the generator refuses rather than answer
#[test]
fn an_initial_state_holding_an_unordered_set_is_refused() {
    for next in ["x' = x", "UNCHANGED x"] {
        assert_verdict(
            next,
            &spec("x", "x = {1, TRUE}", next),
            CFG,
            &[],
            Verdict::Refused,
        );
    }
}
