//! Membership of a value TLC cannot compare with a set's members (TLC 2026.11.28). TLC tests a
//! value against `Nat`, `Int`, `STRING`, a nonempty interval or a listed set only when it is
//! of the members' kind or an untyped model value, and stops otherwise, as on
//! `FALSE \in 0..1000001`. The generator once answered FALSE, so the compiled tiers and a warm
//! check passed where TLC and a cold check stopped, and it still did for a value it knew while
//! compiling, as each state of `Init` is (`InitPredicateListed`)

use crate::support::{Expect, Tlc, assert_every_run, assert_promoted};

#[test]
fn a_value_of_another_kind_is_tlcs_error_on_every_run() {
    for module in [
        "IntervalKind",
        "NatKind",
        "StringKind",
        "EnumIntervalKind",
        "ListedKindBool",
        "ListedKindInt",
    ] {
        assert_every_run(module, &[], &Expect::everywhere(Tlc::Evaluation));
        assert_promoted(module, &Tlc::Evaluation);
    }
    // Init itself tests 2 against {"a"}, where the generator knows each value while compiling
    assert_every_run(
        "InitPredicateListed",
        &[],
        &Expect::everywhere(Tlc::InitEvaluation),
    );
    assert_promoted("InitPredicateListed", &Tlc::InitEvaluation);
    // where a disjunct before it holds, TLC never tests 1 against {"a"}, as once every
    // variable is assigned it evaluates the rest of Init as a Boolean
    assert_every_run(
        "InitShortCircuit",
        &[],
        &Expect::everywhere(Tlc::Passed((1, 2, 1))),
    );
    assert_promoted("InitShortCircuit", &Tlc::Passed((1, 2, 1)));
    // an empty interval holds no value, which TLC answers without comparing; tier 0, which
    // cannot tell how TLC built the set, refuses it
    let compiled_answers = Expect {
        tier0: Tlc::Refused,
        compiled: Tlc::Passed((2, 4, 1)),
        compact: Tlc::Passed((2, 4, 1)),
    };
    assert_every_run("EmptyIntervalKind", &[], &compiled_answers);
    // TLC puts the Reducible operand first in `Nat \cup {"hello"}`, so `0 \in` and `\cap {0}`
    // fail with TLC's comparison error (exit 75), while `"hello" \in` and `0 \in (Nat \cup STRING)`
    // pass on every backend and under forced promotion
    let tier0_only_eval = Expect {
        tier0: Tlc::Evaluation,
        compiled: Tlc::Refused,
        compact: Tlc::Refused,
    };
    assert_every_run("UnionBlocks", &[], &tier0_only_eval);
    assert_promoted("UnionBlocks", &Tlc::Evaluation);
    assert_every_run("UnionBlocksIn", &[], &Expect::everywhere(Tlc::Evaluation));
    assert_promoted("UnionBlocksIn", &Tlc::Evaluation);
    for module in ["UnionBlocksHi", "UnionBlocksNatStr"] {
        assert_every_run(module, &[], &Expect::everywhere(Tlc::Passed((1, 2, 1))));
        assert_promoted(module, &Tlc::Passed((1, 2, 1)));
    }
}
