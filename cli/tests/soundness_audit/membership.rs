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

/// TLC tests set membership by asking `member.equals(query)` even inside aggregates:
/// `Any.equals(a_A)` is FALSE while `a_A.equals(Any)` stops with exit 75
#[test]
fn membership_uses_member_as_left_operand_in_aggregates() {
    let vary = |inv: &str| {
        format!(
            "---- MODULE M ----\nEXTENDS Naturals, TLC, Sequences\nCONSTANTS a_A, a_B\nVARIABLES x, y\nInit == x = 0 /\\ y = a_A\nNext == x' = 1 /\\ y' = a_B\nInv == {inv}\n====\n"
        )
    };
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTANTS a_A = a_A a_B = a_B\n";
    for inv in [
        "<<y>> \\notin {<<Any>>}",
        "[f |-> y] \\notin {[f |-> Any]}",
        "{y} \\notin {{Any}}",
    ] {
        assert_verdict(inv, &vary(inv), cfg, &[], Verdict::Ok(2, 3));
    }
    assert_verdict(
        "member Any then matching y violates",
        &vary("<<a_A>> \\notin {<<Any>>, <<y>>}"),
        cfg,
        &[],
        Verdict::Violated(12, "Inv"),
    );
    for inv in [
        "<<Any>> \\notin {<<y>>}",
        "[f |-> Any] \\notin {[f |-> y]}",
        "{Any} \\notin {{y}}",
    ] {
        assert_verdict(inv, &vary(inv), cfg, &[], Verdict::Error(75));
    }
}

/// TLC checks record-set, function-set, and product membership in its interned field/key
/// order and short-circuits at the first field outside its set: later clashing fields are
/// not tested, while an earlier clashing field raises exit 75
#[test]
fn record_set_membership_follows_tlc_field_order_and_short_circuits() {
    let two_state = |inv: &str| {
        format!(
            "---- MODULE M ----\nEXTENDS Naturals, TLC\nVARIABLE x\nInit == x = 0\nNext == x' = 1\nInv == {inv}\n====\n"
        )
    };
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    for inv in [
        "[zFirst |-> x + 1, aSecond |-> TRUE] \\notin [zFirst: {0}, aSecond: {0}]",
        "[zFirst |-> 1, aSecond |-> TRUE] \\notin [zFirst: {0}, aSecond: {0}]",
        "<<x + 1, TRUE>> \\notin ({0} \\X {0})",
        "[zFirst |-> x + 1, aSecond |-> TRUE] \\notin [{\"zFirst\", \"aSecond\"} -> {0}]",
    ] {
        assert_verdict(inv, &two_state(inv), cfg, &[], Verdict::Ok(2, 3));
    }
    for inv in [
        "[zFirst |-> TRUE, aSecond |-> x + 1] \\notin [zFirst: {0}, aSecond: {0}]",
        "[zFirst |-> TRUE, aSecond |-> 1] \\notin [zFirst: {0}, aSecond: {0}]",
        "<<TRUE, x + 1>> \\notin ({0} \\X {0})",
        "[zFirst |-> TRUE, aSecond |-> x + 1] \\notin [{\"zFirst\", \"aSecond\"} -> {0}]",
    ] {
        assert_verdict(inv, &two_state(inv), cfg, &[], Verdict::Error(75));
    }
}

/// Membership of a powerset in a powerset of a homogeneous set stays O(N log N) instead of
/// scanning every element pairwise
#[test]
fn nested_powerset_membership_stays_fast() {
    let tla = "---- MODULE M ----\nEXTENDS Integers\nVARIABLE x\nInit == x = 0\nNext == x' = x\nASSUME (SUBSET (1..13)) \\in SUBSET {E \\in SUBSET (1..21) : \\A e \\in E : e <= 13}\n====\n";
    let cfg = "INIT Init\nNEXT Next\n";
    assert_verdict("nested powerset", tla, cfg, &[], Verdict::Ok(1, 2));
}
