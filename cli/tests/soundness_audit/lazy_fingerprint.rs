//! When a lazy set raises its error: TLC leaves `a \cap b` and `a \ b` unbuilt in a successor
//! (`SetCapValue`, `SetDiffValue`) and evaluates them only when it fingerprints that successor,
//! which `ModelChecker` does after the CONSTRAINTs and ACTION_CONSTRAINTs keep it. A set that
//! raises an error when evaluated once stopped the run as Next built the successor, so a
//! successor TLC prunes, and never evaluates, failed a check TLC passes. Under a VIEW, TLC
//! fingerprints only the view, so such a set is one warpspec cannot pack. A walk over a
//! universal quantifier of tens of thousands of instances once recursed once per instance,
//! overflowing the generator's stack and growing its memory a thousandfold

use crate::harness::counts;
use crate::support::{BACKENDS, check, modes, write_spec};

/// A spec over `x` and `y` with the definitions `defs`
fn spec(name: &str, defs: &str) -> String {
    format!("---- MODULE {name} ----\nEXTENDS Integers, TLC\nVARIABLES x, y\n{defs}\n====\n")
}

/// A set TLC leaves lazy and that raises an error when evaluated: `{}` is no tuple
const CAP: &str = "((SUBSET {0}) \\cap ({0} \\X {0}))";
const DIFF: &str = "((SUBSET {0}) \\ ({0} \\X {0}))";

/// What TLC 2026.11.28 answers for a case
enum Want {
    /// It passes with these (distinct, generated) counts
    Passes(u64, u64),
    /// It stops with an evaluation error (exit 75) warpspec reports as this kind
    Raises(&'static str),
    /// The invariant `Inv` is violated (exit 12) in a successor whose `y` cannot be printed
    Violated,
}

/// TLC's verdict and counts on both CPU backends under exact, `--compact` and `--spill`
#[test]
fn a_lazy_set_raises_only_in_a_successor_the_constraints_keep() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let next =
        |set: &str| format!("Init == x = 0 /\\ y = {{}}\nNext == x = 0 /\\ x' = 1 /\\ y' = {set}");
    let cases = [
        // the CONSTRAINT prunes the successor before TLC fingerprints it
        (
            "PrunedNextCap",
            next(CAP),
            "CONSTRAINT Keep",
            "Keep == x = 0",
            Want::Passes(1, 2),
        ),
        (
            "PrunedNextDiff",
            next(DIFF),
            "CONSTRAINT Keep",
            "Keep == x = 0",
            Want::Passes(1, 2),
        ),
        (
            "PrunedActionCap",
            next(CAP),
            "ACTION_CONSTRAINT Keep",
            "Keep == x' = 0",
            Want::Passes(1, 2),
        ),
        // TLC checks the invariant on a pruned successor, which reads no lazy set here
        (
            "PrunedInvariant",
            next(CAP),
            "CONSTRAINT Keep\nINVARIANT Inv",
            "Keep == x = 0\nInv == x \\in 0..1",
            Want::Passes(1, 2),
        ),
        // TLC generates the initial state, prunes it and reports 0 distinct
        (
            "PrunedInitCap",
            format!("Init == x = 1 /\\ y = {CAP}\nNext == UNCHANGED <<x, y>>"),
            "CONSTRAINT Keep",
            "Keep == x = 0",
            Want::Passes(0, 1),
        ),
        // a kept successor is fingerprinted, which raises
        (
            "KeptNextCap",
            next(CAP),
            "",
            "",
            Want::Raises("next_evaluation"),
        ),
        (
            "KeptActionDiff",
            next(DIFF),
            "ACTION_CONSTRAINT Keep",
            "Keep == x' = 1",
            Want::Raises("next_evaluation"),
        ),
        // a CONSTRAINT that reads the set raises before anything prunes
        (
            "ConstraintReadsCap",
            next(CAP),
            "CONSTRAINT Keep",
            "Keep == y = {} /\\ x = 0",
            Want::Raises("next_evaluation"),
        ),
        (
            "KeptInitCap",
            format!("Init == x = 0 /\\ y = {CAP}\nNext == UNCHANGED <<x, y>>"),
            "CONSTRAINT Keep",
            "Keep == x = 0",
            Want::Raises("init_evaluation"),
        ),
        // the invariant fails on the pruned successor, whose `y` TLC cannot print either
        (
            "PrunedViolation",
            next(CAP),
            "CONSTRAINT Keep\nINVARIANT Inv",
            "Keep == x = 0\nInv == x = 0",
            Want::Violated,
        ),
    ];
    for (name, defs, cfg, extra, want) in cases {
        let (tla, cfg) = write_spec(
            dir.path(),
            name,
            &spec(name, &format!("{defs}\n{extra}")),
            &format!("INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n{cfg}\n"),
        );
        for backend in BACKENDS {
            for (i, mode) in modes(dir.path(), name).iter().enumerate() {
                let (code, v) = check(&tla, &cfg, backend, mode);
                let what = format!("{name} mode {i} {backend}: {v}");
                match want {
                    Want::Passes(distinct, generated) => {
                        assert_eq!(code, Some(0), "{what}");
                        let (d, g, _) = counts(&v);
                        assert_eq!((d, g), (distinct, generated), "{what}");
                    }
                    Want::Raises(kind) => {
                        assert_eq!(code, Some(75), "{what}");
                        assert_eq!(v["error"]["kind"], kind, "{what}");
                    }
                    Want::Violated => {
                        assert_eq!(code, Some(12), "{what}");
                        assert_eq!(v["violation"]["property"], "Inv", "{what}");
                        assert!(v["trace"].is_null(), "{what}");
                    }
                }
            }
        }
    }
}

/// Under the VIEW `x`, TLC 2026.11.28 never evaluates `y'` and passes with 2 distinct states;
/// the rustc runner, the one that checks a VIEW, stops as unable to pack it rather than raise
/// TLC's error or pass with a set it never evaluated
#[test]
fn a_lazy_set_under_a_view_is_one_warpspec_cannot_pack() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let name = "ViewLazyCap";
    let (tla, cfg) = write_spec(
        dir.path(),
        name,
        &spec(
            name,
            &format!(
                "Init == x = 0 /\\ y = {{}}\nNext == x = 0 /\\ x' = 1 /\\ y' = {CAP}\nVis == x"
            ),
        ),
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nVIEW Vis\n",
    );
    let (code, v) = check(&tla, &cfg, "rustc", &[]);
    assert_eq!(code, Some(75), "{v}");
    assert_eq!(v["error"]["kind"], "encoding_overflow", "{v}");
}

/// `\A i \in 1..60000` walks its instances in constant stack: TLC 2026.11.28 run with
/// `-Xss512m` (its default stack overflows) generates 2 states, 1 distinct
#[test]
fn a_wide_universal_quantifier_walks_in_constant_stack() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let name = "ForallWide";
    let (tla, cfg) = write_spec(
        dir.path(),
        name,
        "---- MODULE ForallWide ----\nEXTENDS Integers\nVARIABLE x\nInit == x = 0\nNext == \\A i \\in 1..60000 : IF i = 1 THEN x' = 0 ELSE x' # i\n====\n",
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
    );
    for backend in BACKENDS {
        let (code, v) = check(&tla, &cfg, backend, &[]);
        assert_eq!(code, Some(0), "{backend}: {v}");
        assert_eq!(counts(&v), (1, 2, 1), "{backend}: {v}");
    }
}
