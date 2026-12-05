//! The first failure TLC meets, in the order it meets them: an initial state that SYMMETRY
//! folds into an earlier one is never checked, so a pruned initial state's failure after it
//! still stops the run, and a step that violates a `[][A]_v` property stops the search before
//! a later successor's error is reached, in memory and spilled

use std::path::Path;

use serde_json::{Value, json};

use crate::harness::{json, repo, run};
use crate::support::{BACKENDS, arg, write_spec};

/// The exit code and report of checking `tla` (module `name`) with `cfg` on `backend`, with
/// `extra` flags
fn check(
    dir: &Path,
    name: &str,
    tla: &str,
    cfg: &str,
    backend: &str,
    extra: &[&str],
) -> (Option<i32>, Value) {
    let (spec, conf) = write_spec(dir, name, tla, cfg);
    let mut args = vec![
        "check",
        arg(&spec),
        arg(&conf),
        "--cpu",
        "--cpu-backend",
        backend,
        "--json",
    ];
    args.extend(extra);
    let out = run(&args);
    (out.status.code(), json(&out))
}

/// The variables of each state of the report's trace
fn trace(v: &Value) -> Vec<Value> {
    v["trace"]
        .as_array()
        .unwrap_or_else(|| panic!("a trace: {v}"))
        .iter()
        .map(|s| s["vars"].clone())
        .collect()
}

/// `x = b` is a copy of `x = a` under the SYMMETRY, so TLC never checks it, and `x = c`,
/// which the CONSTRAINT prunes, is checked next
const SYM: &str = r"---- MODULE InitSymPruned ----
EXTENDS TLC
CONSTANTS A, B, C
VARIABLE x
Init == x \in {A, B, C}
Next == UNCHANGED x
Con == x # C
Sym == Permutations({A, B})
P == x = A
PPass == x # B
Inv == x # C
InvB == x # B
====
";

const SYM_CFG: &str =
    "CONSTANTS A = a B = b C = c\nINIT Init\nNEXT Next\nCONSTRAINT Con\nSYMMETRY Sym\n";

/// TLC: `P` violated by the initial state x = c (exit 13); with `INVARIANT Inv` and
/// `PROPERTY PPass`, `Inv` violated by it (exit 12), as with `INVARIANT InvB Inv`, where the
/// safety search alone runs. The generator must not judge `x = b` and drop the pruned
/// state's failure on its account
#[test]
fn a_state_symmetry_folds_is_not_checked_before_a_pruned_one() {
    let dir = tempfile::tempdir().expect("temp dir");
    let spill = dir.path().join("spill");
    let spill = arg(&spill);
    let liveness: &[&[&str]] = &[&[], &["--spill", spill, "--spill-ram", "0"]];
    let safety: &[&[&str]] = &[
        &[],
        &["--compact", "64"],
        &["--compact", "64", "--spill", spill, "--spill-ram", "0"],
    ];
    let cases: [(&str, i32, &str, &[&[&str]]); 3] = [
        ("PROPERTY P\n", 13, "P", liveness),
        ("INVARIANT Inv\nPROPERTY PPass\n", 12, "Inv", liveness),
        ("INVARIANT InvB Inv\n", 12, "Inv", safety),
    ];
    for b in BACKENDS {
        for (checks, exit, name, modes) in cases {
            for extra in modes {
                let cfg = format!("{SYM_CFG}{checks}");
                let (code, v) = check(dir.path(), "InitSymPruned", SYM, &cfg, b, extra);
                let at = format!("{checks:?} {b} {extra:?}: {v}");
                assert_eq!(code, Some(exit), "{at}");
                assert_eq!(v["violation"]["property"], name, "{at}");
                assert_eq!(trace(&v), [json!({"x": "c"})], "{at}");
            }
        }
    }
}

/// TLC: First's step violates the property (exit 13, trace x = 0, x = 1) before Bad's
/// successor divides by zero, for `[][x' # 1]_x` and for a composition. A model with no TLC
/// runtime operator expands the level before it reports, so its counts are the level's, which
/// docs/architecture.md says can differ from TLC's at a violation
#[test]
fn a_failed_step_stops_the_search_before_a_later_error() {
    let regress = repo().join("specs/regress");
    let dir = tempfile::tempdir().expect("temp dir");
    let spill = dir.path().join("spill");
    let spill = arg(&spill);
    for b in BACKENDS {
        for (module, property) in [("LivePureOrder", "Prop"), ("LivePureOrderCdot", "CdotProp")] {
            for extra in [&[][..], &["--spill", spill, "--spill-ram", "0"]] {
                let spec = regress.join(format!("{module}.tla"));
                let cfg = regress.join(format!("{module}.cfg"));
                let mut args = vec![
                    "check",
                    arg(&spec),
                    arg(&cfg),
                    "--cpu",
                    "--cpu-backend",
                    b,
                    "--json",
                ];
                args.extend(extra);
                let out = run(&args);
                let v = json(&out);
                let at = format!("{module} {b} {extra:?}: {v}");
                assert_eq!(out.status.code(), Some(13), "{at}");
                assert_eq!(v["violation"]["property"], property, "{at}");
                assert_eq!(trace(&v), [json!({"x": 0}), json!({"x": 1})], "{at}");
            }
        }
    }
}
