//! Membership as TLC computes it: a listed set is searched in written order asking each
//! member whether it equals the value, a set TLC must normalize sorts its members and fails
//! where they do not compare, `Seq(S)` against `Seq(T)` compares their bases, and a typed
//! model value tested against `Nat`, `Int` or `STRING` is an error

use crate::support::{Verdict, assert_verdict};

/// The module `M` checking `Inv == x = 0 /\ inv`, with the constants `a_A` and `u`
fn spec(inv: &str) -> String {
    format!(
        "---- MODULE M ----\nEXTENDS Integers, TLC, Sequences, TLCExt\nVARIABLE x\nInit == x = 0\nNext == x' = x\nCONSTANTS a_A, u\nInv == x = 0 /\\ ({inv})\n====\n"
    )
}

const CFG: &str = "INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTANTS a_A = a_A u = u\n";

/// TLC: `Any` listed first equals `a_A` as the member asks it, so the membership holds
/// (exit 0, 1 distinct, 2 generated)
#[test]
fn a_listed_member_is_asked_whether_it_equals_the_value() {
    assert_verdict(
        "Any first",
        &spec("<<a_A>> \\in {<<Any>>, <<a_A>>, 0}"),
        CFG,
        &[],
        Verdict::Ok(1, 2),
    );
}

/// TLC fails evaluating the invariant on the first state (exit 75) for each of these
#[test]
fn membership_errors_as_tlc_does() {
    for inv in [
        // nested sets TLC normalizes to compare
        "<<{1, TRUE}>> \\in {<<{1, TRUE}>>}",
        "<<{1, TRUE}>> \\notin {<<{1}>>}",
        "<<Seq({1})>> \\notin {<<Seq({TRUE})>>}",
        // a typed model value against a set of numbers or strings
        "a_A \\notin Nat",
        "a_A \\notin Int",
        "a_A \\notin STRING",
        // a domain whose members TLC sorts to enumerate it
        "\\A s \\in {{0, TRUE}, {0, FALSE}} : 0 \\in s",
        "\\A s \\in {{0, TRUE}, {0, TRUE}} : 0 \\in s",
        "\\E s \\in {{0, TRUE}, {1, TRUE}} : x \\in s",
    ] {
        assert_verdict(inv, &spec(inv), CFG, &[], Verdict::Error(75));
    }
}
