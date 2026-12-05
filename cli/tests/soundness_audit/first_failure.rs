//! The first failure TLC meets, in the order it meets them, and the counts up to it: an
//! initial state that SYMMETRY folds into an earlier one is never checked, so a pruned initial
//! state's failure after it still stops the run, a pruned initial state's failed invariant
//! comes before a later kept one's, and a step that violates a `[][A]_v` property stops the
//! search before a later successor's error or failed invariant is reached, in memory and
//! spilled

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
/// successor divides by zero, for `[][x' # 1]_x` and for a composition, with 2 states
/// generated and 2 distinct, the count up to that step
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
                assert_eq!(totals(&v), (2, 2), "{at}");
            }
        }
    }
}

/// TLC meets x = 1, which fails Second, before x = 2, which fails First, the cfg's earlier
/// invariant (exit 12, trace x = 0, x = 1); under `LiveSafetyOrderDead.cfg` x = 0's successor
/// x = 2 fails Check before the initial x = 1 deadlocks (exit 12, trace x = 0, x = 2). The
/// liveness pass's replay once stopped there and then reported the level's lowest invariant
/// code or its deadlock: First, and a deadlock at x = 1 (exit 11)
#[test]
fn the_liveness_pass_reports_the_safety_failure_it_stops_at() {
    let regress = repo().join("specs/regress");
    let spec = regress.join("LiveSafetyOrder.tla");
    let dir = tempfile::tempdir().expect("temp dir");
    let spill = dir.path().join("spill");
    let spill = arg(&spill);
    let cases = [
        ("LiveSafetyOrder.cfg", "Second", 1),
        ("LiveSafetyOrderDead.cfg", "Check", 2),
    ];
    for b in BACKENDS {
        for (cfg, invariant, last) in cases {
            for extra in [&[][..], &["--spill", spill, "--spill-ram", "0"]] {
                let cfg_path = regress.join(cfg);
                let mut args = vec![
                    "check",
                    arg(&spec),
                    arg(&cfg_path),
                    "--cpu",
                    "--cpu-backend",
                    b,
                    "--json",
                ];
                args.extend(extra);
                let out = run(&args);
                let v = json(&out);
                let at = format!("{cfg} {b} {extra:?}: {v}");
                assert_eq!(out.status.code(), Some(12), "{at}");
                assert_eq!(v["violation"]["property"], invariant, "{at}");
                assert_eq!(trace(&v), [json!({"x": 0}), json!({"x": last})], "{at}");
            }
        }
    }
}

/// The report's distinct and generated counts
fn totals(v: &Value) -> (u64, u64) {
    let s = &v["stats"];
    (
        s["distinct"]
            .as_u64()
            .unwrap_or_else(|| panic!("distinct: {v}")),
        s["generated"]
            .as_u64()
            .unwrap_or_else(|| panic!("generated: {v}")),
    )
}

/// x = 1 comes before x = 2, which fails the invariant
const LATER: &str = r"---- MODULE LaterInvariant ----
VARIABLE x
Init == x = 0
First == x' = 1
Later == x' = 2
Next == First \/ Later
Act == [][x' # 1]_x
Inv == x # 2
====
";

/// TLC: First's step violates Act (exit 13, trace x = 0, x = 1, 2 states generated and 2
/// distinct) before Later's successor, which fails Inv, is added
#[test]
fn a_failed_step_comes_before_a_later_successors_invariant() {
    let dir = tempfile::tempdir().expect("temp dir");
    let spill = dir.path().join("spill");
    let spill = arg(&spill);
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nPROPERTY Act\n";
    for b in BACKENDS {
        for extra in [&[][..], &["--spill", spill, "--spill-ram", "0"]] {
            let (code, v) = check(dir.path(), "LaterInvariant", LATER, cfg, b, extra);
            let at = format!("{b} {extra:?}: {v}");
            assert_eq!(code, Some(13), "{at}");
            assert_eq!(v["violation"]["property"], "Act", "{at}");
            assert_eq!(trace(&v), [json!({"x": 0}), json!({"x": 1})], "{at}");
            assert_eq!(totals(&v), (2, 2), "{at}");
        }
    }
}

/// The CONSTRAINT prunes x = 0, which fails Zero, and keeps x = 1, which fails One, a lower
/// invariant code
const PRUNED_FIRST: &str = r"---- MODULE PrunedThenKept ----
VARIABLE x
Init == x \in {0, 1}
Next == UNCHANGED x
One == x # 1
Zero == x # 0
Keep == x # 0
Live == <>(x = 2)
====
";

/// TLC checks x = 0 first and stops on Zero (exit 12, trace x = 0), with the liveness pass and
/// with the safety search alone; under -continue it reports both
#[test]
fn a_pruned_initial_state_fails_before_a_later_kept_one() {
    let dir = tempfile::tempdir().expect("temp dir");
    let spill = dir.path().join("spill");
    let spill = arg(&spill);
    let base = "INIT Init\nNEXT Next\nCONSTRAINT Keep\nINVARIANTS One Zero\n";
    let liveness: &[&[&str]] = &[&[], &["--spill", spill, "--spill-ram", "0"]];
    let safety: &[&[&str]] = &[
        &[],
        &["--compact", "64"],
        &["--compact", "64", "--spill", spill, "--spill-ram", "0"],
    ];
    for b in BACKENDS {
        for (checks, modes) in [("PROPERTY Live\n", liveness), ("", safety)] {
            for extra in modes {
                let cfg = format!("{base}{checks}");
                let (code, v) = check(dir.path(), "PrunedThenKept", PRUNED_FIRST, &cfg, b, extra);
                let at = format!("{checks:?} {b} {extra:?}: {v}");
                assert_eq!(code, Some(12), "{at}");
                assert_eq!(v["violation"]["property"], "Zero", "{at}");
                assert_eq!(trace(&v), [json!({"x": 0})], "{at}");
            }
        }
        let (code, v) = check(
            dir.path(),
            "PrunedThenKept",
            PRUNED_FIRST,
            base,
            b,
            &["--continue"],
        );
        assert_eq!(code, Some(12), "{b}: {v}");
        let mut names: Vec<&str> = v["violations"]
            .as_array()
            .unwrap_or_else(|| panic!("violations: {v}"))
            .iter()
            .filter_map(|f| f["name"].as_str())
            .collect();
        names.sort_unstable();
        assert_eq!(names, ["One", "Zero"], "{b}: {v}");
    }
}

/// One initial state of six model values whose orbit under the SYMMETRY has 720 images, each
/// as large as the state's values: a safety model has no check whose order needs them, so the
/// generator makes none. TLC: no error, 2 states generated, 1 distinct
#[cfg(target_os = "linux")]
#[test]
fn a_safety_model_keeps_no_initial_orbit() {
    use std::os::unix::process::CommandExt;

    let blob = format!("\"{}\"", "s".repeat(113_000));
    let ink = vec!["Blob"; 64].join(", ");
    let tla = format!(
        "---- MODULE SymOrbit ----\nEXTENDS TLC\nCONSTANTS Models, a, b, c, d, e, f\nVARIABLES ids, ink\nBlob == {blob}\nInit == ids = <<a, b, c, d, e, f>> /\\ ink = <<{ink}>>\nNext == UNCHANGED <<ids, ink>>\nSym == Permutations(Models)\n====\n"
    );
    let cfg = "INIT Init\nNEXT Next\nSYMMETRY Sym\nCONSTANT Models = {a, b, c, d, e, f}\nCONSTANTS a = a b = b c = c d = d e = e f = f\n";
    let dir = tempfile::tempdir().expect("temp dir");
    let (spec, conf) = write_spec(dir.path(), "SymOrbit", &tla, cfg);
    let mut cmd = crate::harness::warpspec(&[
        "check",
        arg(&spec),
        arg(&conf),
        "--cpu",
        "--cpu-backend",
        "jit",
        "--json",
        "--no-cache",
    ]);
    // the 720 images of the state's values took over 4 GiB
    let limit = libc::rlimit {
        rlim_cur: 4 << 30,
        rlim_max: 4 << 30,
    };
    // SAFETY: setrlimit is async-signal-safe and touches no memory of the parent's
    unsafe {
        cmd.pre_exec(move || {
            if libc::setrlimit(libc::RLIMIT_AS, &limit) == 0 {
                Ok(())
            } else {
                Err(std::io::Error::last_os_error())
            }
        });
    }
    let out = cmd.output().expect("run warpspec");
    let v = json(&out);
    assert_eq!(out.status.code(), Some(0), "{v}");
    assert_eq!(totals(&v), (1, 2), "{v}");
}
