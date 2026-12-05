//! TLC's simulator checks a successor's invariants and action properties before its
//! CONSTRAINT and ACTION_CONSTRAINT, where warpspec's walk checks the constraints first, as
//! TLC's search does. A constraint that raised an error on a successor whose invariant fails
//! was reported as the constraint's error, which TLC never meets; such a stop is now refused
//! rather than answered in the wrong order

use crate::support::{BACKENDS, tlc, write_spec};

/// TLC (2026.12.05) under `-simulate num=1 -depth 3`: x = 1 breaks Inv before C or A raise
/// their Assert (exit 12); with an invariant that holds the Assert is an unexpected exception
/// (exit 255). With no invariant TLC meets the Assert first too, which warpspec reports as its
/// search does (exit 14), its known difference from TLC's 255
const SPEC: &str = "---- MODULE SimOrder ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x' = 1
Inv == x = 0
Ok == x \\in 0..1
C == IF x = 1 THEN Assert(FALSE, \"LATER-CONSTRAINT\") ELSE TRUE
A == IF x' = 1 THEN Assert(FALSE, \"LATER-ACTION-CONSTRAINT\") ELSE TRUE
====
";

#[test]
fn a_simulated_constraint_error_is_refused() {
    let dir = tempfile::tempdir().expect("temp dir");
    let d = dir.path();
    let cases = [
        ("SimStateInv", "INVARIANT Inv\nCONSTRAINT C\n", "CONSTRAINT"),
        (
            "SimActionInv",
            "INVARIANT Inv\nACTION_CONSTRAINT A\n",
            "ACTION_CONSTRAINT",
        ),
        (
            "SimStateHolds",
            "INVARIANT Ok\nCONSTRAINT C\n",
            "CONSTRAINT",
        ),
    ];
    for (name, cfg, constraint) in cases {
        let tla = SPEC.replace("SimOrder", name);
        write_spec(d, name, &tla, &format!("INIT Init\nNEXT Next\n{cfg}"));
        for b in BACKENDS {
            let (code, text) = tlc(
                d,
                b,
                &["-simulate", "num=1", "-depth", "3", "-seed", "1", name],
            );
            assert_eq!(code, Some(1), "{name} {b}: {text}");
            assert!(
                text.contains(&format!(
                    "the simulation stopped on an error the {constraint} raised on a successor of action Next"
                )) && text.contains("so warpspec cannot answer as TLC does")
                    && !text.contains("Invariant")
                    && !text.contains("LATER-")
                    && !text.contains("The behavior up to this point is"),
                "{name} {b}: {text}"
            );
        }
    }
    for (name, cfg) in [
        ("SimStateAlone", "CONSTRAINT C\n"),
        ("SimActionAlone", "ACTION_CONSTRAINT A\n"),
    ] {
        let tla = SPEC.replace("SimOrder", name);
        write_spec(d, name, &tla, &format!("INIT Init\nNEXT Next\n{cfg}"));
        for b in BACKENDS {
            let (code, text) = tlc(
                d,
                b,
                &["-simulate", "num=1", "-depth", "3", "-seed", "1", name],
            );
            assert_eq!(code, Some(14), "{name} {b}: {text}");
            assert!(
                text.contains("The first argument of Assert evaluated to FALSE")
                    && text.contains("The behavior up to this point is")
                    && !text.contains("cannot answer as TLC does"),
                "{name} {b}: {text}"
            );
        }
    }
}
