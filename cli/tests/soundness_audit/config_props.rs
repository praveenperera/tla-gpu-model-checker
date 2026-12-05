//! What TLC refuses as it reads the cfg's PROPERTYs and substitutions and builds the tableau:
//! a node of the tableau below temporal level is one atom, `ENABLED` and `TLCGet` read the
//! state, an infix `\/` nests to the left while a bulleted list is one node, a conjunct
//! held as FALSE makes the spec trivially false at any depth, and a constant's `<-` to a
//! definition that reads the state fails where computing it fails

use crate::support::{Verdict, assert_verdict, assert_verdicts};

/// The module `M` with `defs` and the PROPERTY `P`
fn spec(defs: &str) -> String {
    format!(
        "---- MODULE M ----\nEXTENDS Integers, TLC, Sequences\nVARIABLE x\nCONSTANT C\nInit == x = 0\nNext == x' = x\n{defs}\n====\n"
    )
}

const PROP: &str = "INIT Init\nNEXT Next\nPROPERTY P\nCONSTANT C = 0\n";

/// TLC keeps each of these disjunctions as a formula, not the constant TRUE, so checks the
/// property (exit 0, 1 distinct, 2 generated); `--compact` skips liveness and agrees
#[test]
fn a_state_part_of_a_tableau_node_is_no_tautology() {
    for p in [
        "(TRUE \\/ ENABLED Next) \\/ <>(x = 1)",
        "TRUE \\/ ENABLED Next \\/ <>(x = 1)",
        "(FALSE /\\ ENABLED Next) => <>(x = 1)",
        "(TRUE \\/ (\\E i \\in {0} : ENABLED Next)) \\/ <>(x = 1)",
        "(TRUE \\/ TLCGet(\"diameter\") = x) \\/ <>(x = 1)",
        "(TRUE \\/ TLCGet(\"diameter\") = 0) \\/ <>(x = 1)",
    ] {
        assert_verdict(p, &spec(&format!("P == {p}")), PROP, &[], Verdict::Ok(1, 2));
    }
}

/// TLC: a bulleted list is one node, whose constant TRUE folds it to a tautology (exit 77),
/// as does the right-nested infix form
#[test]
fn a_bulleted_disjunction_folds_to_a_tautology() {
    for p in [
        "\\/ TRUE\n     \\/ ENABLED Next\n     \\/ <>(x = 1)",
        "TRUE \\/ (ENABLED Next \\/ <>(x = 1))",
    ] {
        assert_verdicts(
            p,
            &spec(&format!("P == {p}")),
            PROP,
            &[],
            Verdict::Error(77),
            Verdict::Ok(1, 2),
        );
    }
}

/// TLC splits a PROPERTY's conjunctions at any level, through definitions, LETs and
/// operator arguments, and stops on a conjunct it holds as FALSE ("The spec is trivially
/// false", exit 151) or as no Boolean (exit 151), before any state
#[test]
fn a_conjunct_held_as_false_makes_the_spec_trivially_false() {
    for defs in [
        "P == (FALSE /\\ x = 0) /\\ (TRUE \\/ <>(x = 1))",
        "P == x = 0 /\\ <>(x = 1) /\\ FALSE",
        "D == FALSE\nP == D /\\ <>(x = 1)",
        "D == C = 1\nP == x = 0 /\\ D",
        "Op(a) == a /\\ x = 0\nP == Op(FALSE) /\\ <>(x = 1)",
        "P == LET L == FALSE IN L /\\ <>(x = 1)",
        "D == 3\nP == D /\\ <>(x = 1)",
    ] {
        assert_verdict(defs, &spec(defs), PROP, &[], Verdict::Error(151));
    }
}

/// TLC: FALSE under `\/` is no conjunct, so the property is checked and fails on the
/// first state (exit 13) where liveness is checked
#[test]
fn false_under_a_disjunction_is_checked() {
    let defs = "P == (x = 0 /\\ FALSE) \\/ <>(x = 1)";
    assert_verdicts(
        defs,
        &spec(defs),
        PROP,
        &[],
        Verdict::Violated(13, "P"),
        Verdict::Ok(1, 2),
    );
}

/// TLC computes `R` for `C <- R` at startup: an `Assert` failing in the branch `IF TRUE`
/// takes, with R reading `x` in the other, is a non-constant substitution (exit 151),
/// while one that computes stands (exit 0, 1 distinct, 2 generated)
#[test]
fn a_constant_substitution_fails_where_computing_it_fails() {
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTANT C <- R\n";
    let tla = |r: &str, inv: &str| {
        format!(
            "---- MODULE M ----\nEXTENDS Integers, TLC\nVARIABLE x\nInit == x = 0\nNext == x' = x\nCONSTANT C\nR == {r}\nInv == {inv}\n====\n"
        )
    };
    assert_verdict(
        "Assert(FALSE)",
        &tla(
            "IF TRUE THEN Assert(FALSE, \"bad\") ELSE x = 0",
            "IF x = 0 THEN TRUE ELSE C",
        ),
        cfg,
        &[],
        Verdict::Error(151),
    );
    assert_verdict(
        "Assert(TRUE)",
        &tla("IF TRUE THEN Assert(TRUE, \"ok\") ELSE x = 0", "C"),
        cfg,
        &[],
        Verdict::Ok(1, 2),
    );
}

/// TLC keeps a Java method in its cfg `defns` table for standard nullary operators such as
/// `Nat`, `Int`, and `Any`: giving one a cfg value (`CONSTANT Nat = TRUE`) overrides
/// expression evaluation (`Inv == Nat`), not the top-level cfg entry, so `INVARIANT Nat`,
/// `PROPERTY Nat`, and `CONSTRAINT Nat` (and `Foo <- Nat`) still fail with exit 151, while
/// expression-level uses and explicit `Nat <- Inv` / `Nat <- TRUE` keep working
#[test]
fn standard_operator_cfg_value_remains_java_method_for_cfg_checks() {
    let base = |ext: &str, extra: &str| {
        format!(
            "---- MODULE M ----\nEXTENDS {ext}\nVARIABLE x\nInit == x = 0\nNext == UNCHANGED x\n{extra}\n====\n"
        )
    };
    for (label, ext, extra, cfg) in [
        (
            "INVARIANT Nat with Nat = TRUE",
            "Naturals",
            "",
            "INIT Init\nNEXT Next\nCONSTANT Nat = TRUE\nINVARIANT Nat\n",
        ),
        (
            "PROPERTY Nat with Nat = TRUE",
            "Naturals",
            "",
            "INIT Init\nNEXT Next\nCONSTANT Nat = TRUE\nPROPERTY Nat\n",
        ),
        (
            "CONSTRAINT Nat with Nat = TRUE",
            "Naturals",
            "",
            "INIT Init\nNEXT Next\nCONSTANT Nat = TRUE\nCONSTRAINT Nat\n",
        ),
        (
            "INVARIANT Int with Int = TRUE",
            "Integers",
            "",
            "INIT Init\nNEXT Next\nCONSTANT Int = TRUE\nINVARIANT Int\n",
        ),
        (
            "PROPERTY Int with Int = TRUE",
            "Integers",
            "",
            "INIT Init\nNEXT Next\nCONSTANT Int = TRUE\nPROPERTY Int\n",
        ),
        (
            "INVARIANT Any with Any = TRUE",
            "TLC",
            "",
            "INIT Init\nNEXT Next\nCONSTANT Any = TRUE\nINVARIANT Any\n",
        ),
        (
            "PROPERTY Any with Any = TRUE",
            "TLC",
            "",
            "INIT Init\nNEXT Next\nCONSTANT Any = TRUE\nPROPERTY Any\n",
        ),
        (
            "INVARIANT Foo with Foo <- Nat",
            "Naturals",
            "CONSTANT Foo",
            "INIT Init\nNEXT Next\nCONSTANT Foo <- Nat\nINVARIANT Foo\n",
        ),
        (
            "PROPERTY Foo with Foo <- Nat",
            "Naturals",
            "CONSTANT Foo",
            "INIT Init\nNEXT Next\nCONSTANT Foo <- Nat\nPROPERTY Foo\n",
        ),
    ] {
        assert_verdict(label, &base(ext, extra), cfg, &[], Verdict::Error(151));
    }
    for (label, ext, extra, cfg) in [
        (
            "Inv == Nat with Nat = TRUE",
            "Naturals",
            "Inv == Nat",
            "INIT Init\nNEXT Next\nCONSTANT Nat = TRUE\nINVARIANT Inv\n",
        ),
        (
            "P == []Nat with Nat = TRUE",
            "Naturals",
            "P == []Nat",
            "INIT Init\nNEXT Next\nCONSTANT Nat = TRUE\nPROPERTY P\n",
        ),
        (
            "INVARIANT Nat with Nat <- Inv",
            "Naturals",
            "Inv == x = 0",
            "INIT Init\nNEXT Next\nCONSTANT Nat <- Inv\nINVARIANT Nat\n",
        ),
        (
            "CONSTRAINT Nat with Nat <- TRUE",
            "Naturals",
            "",
            "INIT Init\nNEXT Next\nCONSTANT Nat <- TRUE\nCONSTRAINT Nat\n",
        ),
    ] {
        assert_verdict(label, &base(ext, extra), cfg, &[], Verdict::Ok(1, 2));
    }
}

/// TLC puts the root's definitions, constants and their cfg values into its cfg table first,
/// then replaces with its Java method every definition of a loaded standard module that has
/// one, a module loaded only by a named INSTANCE included, and only then applies `x <- y`. So
/// a spec's own `Nat` beside `I == INSTANCE Naturals` is the Java method to the cfg's
/// INVARIANT, CONSTRAINT and `<-` (exit 151), while `Inv == Nat` still means the spec's.
/// Checked against TLC 2.19
#[test]
fn a_named_instance_java_method_wins_the_cfg_table() {
    let base = |defs: &str| {
        format!(
            "---- MODULE M ----\nEXTENDS TLC\nVARIABLES x\nInit == x = 0\nNext == x' = x\n{defs}\n====\n"
        )
    };
    for (defs, cfg) in [
        ("I == INSTANCE Naturals\nNat == x = 0", "INVARIANT Nat\n"),
        (
            "I == INSTANCE Naturals\nCONSTANT Nat\nInv == Nat",
            "CONSTANT Nat = TRUE\nINVARIANT Nat\n",
        ),
        ("I == INSTANCE Sequences\nLen == x = 0", "INVARIANT Len\n"),
        (
            "I == INSTANCE Naturals\nNat == x = 0\nC == FALSE",
            "CONSTANT C <- Nat\nINVARIANT C\n",
        ),
        ("I == INSTANCE Naturals\nNat == x # 0", "CONSTRAINT Nat\n"),
        ("I == INSTANCE Naturals\nNat == Next", "INVARIANT Nat\n"),
        (
            "I == INSTANCE Naturals\nNat == x = 0\nC == FALSE\nInv == C",
            "CONSTANT C <- Nat\nINVARIANT Inv\n",
        ),
    ] {
        let cfg = format!("INIT Init\nNEXT Next\n{cfg}");
        assert_verdict(defs, &base(defs), &cfg, &[], Verdict::Error(151));
    }
    let defs = "I == INSTANCE Naturals\nNat == x = 0\nInv == Nat";
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    assert_verdict(defs, &base(defs), cfg, &[], Verdict::Ok(1, 2));
}
