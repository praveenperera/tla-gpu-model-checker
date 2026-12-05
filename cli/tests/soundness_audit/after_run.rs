//! What TLC evaluates as it computes the states and once the check is done comes in TLC's
//! order: a `_POSSIBLE` predicate that fails on an initial state is TLC's error there, before
//! a PROPERTY that state breaks, an invariant that fails to evaluate on it, or an error the
//! search meets later; one that fails on a successor is refused rather than hidden behind
//! Next's later error; a POSTCONDITION reads the files as the ASSUMEs left them on disk; and
//! a `TLCGet("config")` field whose value only TLC knows is refused; and TLC's depth-first
//! search checks no postcondition at all

use std::path::Path;

use serde_json::Value;

use crate::harness::{json, run};
use crate::support::{BACKENDS, arg, write_spec};

/// The exit code and report of checking `tla` (module `name`) with `cfg` on `backend`, one
/// thread
fn check(dir: &Path, name: &str, tla: &str, cfg: &str, backend: &str) -> (Option<i32>, Value) {
    let (spec, conf) = write_spec(dir, name, tla, cfg);
    let out = run(&[
        "check",
        arg(&spec),
        arg(&conf),
        "--cpu",
        "--cpu-backend",
        backend,
        "--threads",
        "1",
        "--json",
    ]);
    (out.status.code(), json(&out))
}

/// TLC (2026.11.28): WITNESS ERROR computing the initial states, exit 75
const BEFORE_PROPERTY: &str = "---- MODULE BeforeProperty ----
EXTENDS TLC
VARIABLE x
Init == x = 0
Next == UNCHANGED x
P == x = 1
Witness == IF x = 0 THEN Assert(FALSE, \"WITNESS ERROR\") ELSE TRUE
====
";

/// TLC (2026.11.28): WITNESS ERROR computing the initial states, exit 75, before NEXT ERROR
const BEFORE_SEARCH_ERROR: &str = "---- MODULE CompetingFaults ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
Next == IF x = 0 THEN x' = 1 ELSE Assert(FALSE, \"NEXT ERROR\") /\\ UNCHANGED x
Witness == IF x = 0 THEN Assert(FALSE, \"WITNESS ERROR\") ELSE TRUE
====
";

/// TLC (2026.11.28): WITNESS ERROR generating x = 1, exit 14, before NEXT ERROR expanding it
const BEFORE_NEXT: &str = "---- MODULE BeforeNext ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == IF x = 0 THEN x' = 1 ELSE Assert(FALSE, \"NEXT ERROR\") /\\ UNCHANGED x
Witness == IF x = 1 THEN Assert(FALSE, \"WITNESS ERROR\") ELSE TRUE
====
";

#[test]
fn a_possible_failure_on_an_initial_state_comes_first() {
    let dir = tempfile::tempdir().expect("temp dir");
    for b in BACKENDS {
        for (name, tla, cfg) in [
            (
                "BeforeProperty",
                BEFORE_PROPERTY,
                "INIT Init\nNEXT Next\nPROPERTY P\n_POSSIBLE Witness\n",
            ),
            (
                "CompetingFaults",
                BEFORE_SEARCH_ERROR,
                "INIT Init\nNEXT Next\n_POSSIBLE Witness\n",
            ),
        ] {
            let (code, v) = check(dir.path(), name, tla, cfg, b);
            assert_eq!(code, Some(75), "{b} {name}: {v}");
            assert_eq!(v["error"]["kind"], "possible_evaluation", "{b} {name}: {v}");
            assert!(v["trace"].is_null(), "{b} {name}: {v}");
        }
    }
}

#[test]
fn a_possible_failure_on_a_successor_is_not_hidden_by_a_later_error() {
    let dir = tempfile::tempdir().expect("temp dir");
    for b in BACKENDS {
        let cfg = "INIT Init\nNEXT Next\n_POSSIBLE Witness\n";
        let (code, v) = check(dir.path(), "BeforeNext", BEFORE_NEXT, cfg, b);
        assert_eq!(code, Some(1), "{b}: {v}");
        assert_eq!(v["result"], "stopped", "{b}: {v}");
        let text = v.to_string();
        assert!(text.contains("_POSSIBLE Witness"), "{b}: {v}");
        assert!(!text.contains("NEXT ERROR"), "{b}: {v}");
    }
}

/// TLC (2026.11.28): the ASSUME rewrote value.json to `[false]`, so Check is false, exit 10
#[test]
fn a_postcondition_reads_what_the_assumes_wrote() {
    let dir = tempfile::tempdir().expect("temp dir");
    let value = dir.path().join("value.json");
    let tla = format!(
        "---- MODULE PostFresh ----
EXTENDS TLC, Json, Naturals
VARIABLE x
ASSUME JsonSerialize(\"{0}\", <<FALSE>>)
Init == x = 0
Next == UNCHANGED x
Check == TLCGet(\"generated\") > 0 /\\ JsonDeserialize(\"{0}\")[1]
====
",
        arg(&value)
    );
    for b in BACKENDS {
        std::fs::write(&value, "[true]\n").expect("write the value");
        let cfg = "INIT Init\nNEXT Next\nPOSTCONDITION Check\n";
        let (code, v) = check(dir.path(), "PostFresh", &tla, cfg, b);
        assert_eq!(code, Some(10), "{b}: {v}");
        assert_eq!(v["violation"]["kind"], "postcondition", "{b}: {v}");
        assert_eq!(v["violation"]["property"], "Check", "{b}: {v}");
    }
}

/// TLC (2026.11.28): WITNESS ERROR generating x = 1, exit 14, before the pruned x = 2 that
/// fails Good; the witness search places W's error first, an error warpspec does not give
const HIDDEN_WITNESS: &str = "---- MODULE HiddenWitness ----
EXTENDS TLC, Naturals
VARIABLE x
Init == x = 0
Next == (x' = 1) \\/ (x' = 2)
Good == x # 2
W == IF x = 1 THEN Assert(FALSE, \"WITNESS\") ELSE TRUE
====
";

/// TLC (2026.11.28): P fails on the initial x = 0 before Inv fails on x = 1, exit 75; warpspec
/// cannot evaluate P on x = 1, so which initial state TLC computed first is not known
const EARLY_INIT: &str = "---- MODULE EarlyInit ----
EXTENDS TLC, Naturals
VARIABLE x
Init == x \\in {0, 1}
Next == UNCHANGED x
P == IF x = 0 THEN Assert(FALSE, \"FIRST\") ELSE x \\in 1
Inv == x # 1
====
";

#[test]
fn a_possible_replay_tlc_may_stop_on_hides_the_violation() {
    let dir = tempfile::tempdir().expect("temp dir");
    for b in BACKENDS {
        for (name, tla, cfg, outcome) in [
            (
                "HiddenWitness",
                HIDDEN_WITNESS,
                "INIT Init\nNEXT Next\nCONSTRAINT Good\nINVARIANT Good\n_POSSIBLE W\n",
                "failed",
            ),
            (
                "EarlyInit",
                EARLY_INIT,
                "INIT Init\nNEXT Next\nINVARIANT Inv\n_POSSIBLE P\n",
                "unknown",
            ),
        ] {
            let (code, v) = check(dir.path(), name, tla, cfg, b);
            assert_eq!(code, Some(1), "{b} {name}: {v}");
            assert_eq!(v["result"], "stopped", "{b} {name}: {v}");
            assert!(v["violation"].is_null(), "{b} {name}: {v}");
            // no counterexample of a failure TLC need not reach
            assert!(v["trace"].is_null(), "{b} {name}: {v}");
            let checked = &v["postcondition"]["checked"][0];
            assert_eq!(checked["kind"], "possible", "{b} {name}: {v}");
            assert_eq!(checked["outcome"], outcome, "{b} {name}: {v}");
        }
    }
}

/// `--no-trace` hides the counterexample from the dumps as from the report, as before the
/// dumps were written among the POSTCONDITIONs
#[test]
fn a_hidden_trace_is_dumped_nowhere() {
    let dir = tempfile::tempdir().expect("temp dir");
    let tla = "---- MODULE Hidden ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = 1
Inv == x = 0
====
";
    for b in BACKENDS {
        let (spec, conf) = write_spec(
            dir.path(),
            "Hidden",
            tla,
            "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        );
        let dump = dir.path().join(format!("{b}.json"));
        let out = run(&[
            "check",
            arg(&spec),
            arg(&conf),
            "--cpu",
            "--cpu-backend",
            b,
            "--threads",
            "1",
            "--tlc-ints",
            "--no-trace",
            "--dump-trace-json",
            arg(&dump),
            "--json",
        ]);
        let v = json(&out);
        assert_eq!(out.status.code(), Some(12), "{b}: {v}");
        assert!(v["trace"].is_null(), "{b}: {v}");
        assert!(!dump.exists(), "{b}: {v}");
    }
}

/// TLC picks its fingerprint polynomial at random unless -fp gives one, so `warpspec check`,
/// which takes no -fp, refuses to read it, and still reads the config record's other fields
#[test]
fn a_random_fingerprint_is_refused_and_the_other_fields_read() {
    let dir = tempfile::tempdir().expect("temp dir");
    let spec = |field: &str, value: &str| {
        format!(
            "---- MODULE Fp ----
EXTENDS TLC
VARIABLE x
Init == x = TLCGet(\"config\").{field}
Next == UNCHANGED x
Inv == x = {value}
====
"
        )
    };
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    for b in BACKENDS {
        let (code, v) = check(dir.path(), "Fp", &spec("mode", "\"bfs\""), cfg, b);
        assert_eq!(code, Some(0), "{b}: {v}");
        let (code, v) = check(dir.path(), "Fp", &spec("fingerprint", "\"0\""), cfg, b);
        assert_eq!(code, Some(1), "{b}: {v}");
        assert!(
            v.to_string()
                .contains("TLC picks its fingerprint polynomial at random"),
            "{b}: {v}"
        );
    }
}

/// TLC (2026.11.28): the predicate's Assert on the initial state, exit 75, before the
/// invariant that fails to evaluate there; no counterexample
const BEFORE_INIT_INV: &str = "---- MODULE BeforeInitInv ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x' = x
Inv == 1 \\div x = 0
Seen == x = 0 /\\ Assert(FALSE, \"possible-before-invariant\")
====
";

/// TLC (2026.11.28): `install` is where TLC is installed, never "", so Seen is never
/// witnessed and TLC exits 10
const INSTALL: &str = "---- MODULE Install ----
EXTENDS TLC
VARIABLE x
Init == x = 0
Next == x' = x
Seen == x = 0 /\\ TLCGet(\"config\").install = \"\"
====
";

#[test]
fn an_initial_state_error_does_not_hide_the_possible_failure_before_it() {
    let dir = tempfile::tempdir().expect("temp dir");
    for b in BACKENDS {
        let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n_POSSIBLE Seen\n";
        let (code, v) = check(dir.path(), "BeforeInitInv", BEFORE_INIT_INV, cfg, b);
        assert_eq!(code, Some(75), "{b}: {v}");
        assert_eq!(v["error"]["kind"], "possible_evaluation", "{b}: {v}");
        assert!(v["trace"].is_null(), "{b}: {v}");
    }
}

#[test]
fn a_config_field_warpspec_does_not_know_is_refused() {
    let dir = tempfile::tempdir().expect("temp dir");
    for b in BACKENDS {
        let cfg = "INIT Init\nNEXT Next\n_POSSIBLE Seen\n";
        let (code, v) = check(dir.path(), "Install", INSTALL, cfg, b);
        assert_eq!(code, Some(1), "{b}: {v}");
        assert_eq!(v["result"], "stopped", "{b}: {v}");
        assert!(
            v.to_string()
                .contains("TLCGet(\\\"config\\\").install: TLC reports the directory"),
            "{b}: {v}"
        );
    }
}

/// TLC (2026.11.28): `-workers 2 -simulate num=1` walks one behavior on each worker and
/// reports 2 traces, so Init is x = 2 and fails Inv, exit 12; `warpspec check` walking 2
/// behaviors on 2 threads is that run
const SIM_WORKERS: &str = "---- MODULE SimWorkers ----
EXTENDS TLC
VARIABLE x
Init == x = TLCGet(\"config\").traces
Next == UNCHANGED x
Inv == x = 1
====
";

#[test]
fn a_simulation_reports_its_traces_times_the_workers() {
    let dir = tempfile::tempdir().expect("temp dir");
    let (spec, conf) = write_spec(
        dir.path(),
        "SimWorkers",
        SIM_WORKERS,
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
    );
    for b in BACKENDS {
        let out = run(&[
            "check",
            arg(&spec),
            arg(&conf),
            "--cpu",
            "--cpu-backend",
            b,
            "--threads",
            "2",
            "--simulate",
            "--num-traces",
            "2",
            "--depth",
            "1",
            "--seed",
            "1",
            "--json",
        ]);
        let v = json(&out);
        assert_eq!(out.status.code(), Some(12), "{b}: {v}");
        assert_eq!(v["violation"]["property"], "Inv", "{b}: {v}");
        assert_eq!(v["trace"][0]["vars"]["x"], 2, "{b}: {v}");
    }
}

/// TLC (2026.11.28): `-postCondition` option modules and their transitive dependencies stay
/// in their own scope: model CFG constants do not override option-only definitions or bind
/// option-only CONSTANT declarations, and option-only definitions are invisible to the model
/// CFG (while shared EXTENDS modules still share CFG constants)
#[test]
fn postcondition_option_scope_boundaries_match_tlc() {
    let run_tlc = crate::support::tlc;

    // NestedScope: model sets CONSTANT Shared = TRUE; Addon extends Support (Shared == FALSE);
    // TLC exits 10 (Post is false)
    let nested = tempfile::tempdir().expect("temp dir");
    std::fs::write(
        nested.path().join("Support.tla"),
        "---- MODULE Support ----\nShared == FALSE\n====\n",
    )
    .unwrap();
    std::fs::write(
        nested.path().join("Addon.tla"),
        "---- MODULE Addon ----\nEXTENDS Support\nPost == Shared\n====\n",
    )
    .unwrap();
    std::fs::write(
        nested.path().join("NestedScope.tla"),
        "---- MODULE NestedScope ----\nCONSTANT Shared\nVARIABLE x\nInit == x = 0\nNext == UNCHANGED x\n====\n",
    )
    .unwrap();
    std::fs::write(
        nested.path().join("NestedScope.cfg"),
        "INIT Init\nNEXT Next\nCONSTANT Shared = TRUE\n",
    )
    .unwrap();

    // CfgScope: model CFG names INVARIANT Hidden defined only in Addon; TLC exits 151
    let cfg_scope = tempfile::tempdir().expect("temp dir");
    std::fs::write(
        cfg_scope.path().join("Addon.tla"),
        "---- MODULE Addon ----\nHidden == TRUE\nPost == TRUE\n====\n",
    )
    .unwrap();
    std::fs::write(
        cfg_scope.path().join("CfgScope.tla"),
        "---- MODULE CfgScope ----\nVARIABLE x\nInit == x = 0\nNext == UNCHANGED x\n====\n",
    )
    .unwrap();
    std::fs::write(
        cfg_scope.path().join("CfgScope.cfg"),
        "INIT Init\nNEXT Next\nINVARIANT Hidden\n",
    )
    .unwrap();

    // PostOutsideConstant: CFG assigns Foo = TRUE, only Addon declares CONSTANT Foo;
    // TLC exits 10 (evaluating P fails)
    let outside = tempfile::tempdir().expect("temp dir");
    std::fs::write(
        outside.path().join("Addon.tla"),
        "---- MODULE Addon ----\nCONSTANT Foo\nP == Foo\n====\n",
    )
    .unwrap();
    std::fs::write(
        outside.path().join("PostOutsideConstant.tla"),
        "---- MODULE PostOutsideConstant ----\nVARIABLE x\nInit == x = 0\nNext == UNCHANGED x\n====\n",
    )
    .unwrap();
    std::fs::write(
        outside.path().join("PostOutsideConstant.cfg"),
        "INIT Init\nNEXT Next\nCONSTANT Foo = TRUE\n",
    )
    .unwrap();

    // SharedDep: both model and Addon extend Common (CONSTANT Shared = TRUE); TLC exits 0
    let shared = tempfile::tempdir().expect("temp dir");
    std::fs::write(
        shared.path().join("Common.tla"),
        "---- MODULE Common ----\nCONSTANT Shared\n====\n",
    )
    .unwrap();
    std::fs::write(
        shared.path().join("Addon.tla"),
        "---- MODULE Addon ----\nEXTENDS Common\nPost == Shared\n====\n",
    )
    .unwrap();
    std::fs::write(
        shared.path().join("SharedDep.tla"),
        "---- MODULE SharedDep ----\nEXTENDS Common\nVARIABLE x\nInit == x = 0\nNext == UNCHANGED x\n====\n",
    )
    .unwrap();
    std::fs::write(
        shared.path().join("SharedDep.cfg"),
        "INIT Init\nNEXT Next\nCONSTANT Shared = TRUE\n",
    )
    .unwrap();

    for b in BACKENDS {
        let (code, text) = run_tlc(
            nested.path(),
            b,
            &["-postCondition", "Addon!Post", "NestedScope"],
        );
        assert_eq!(code, Some(10), "{b} NestedScope: {text}");
        assert!(
            text.contains("Postcondition Post") && text.contains("of module Addon is false."),
            "{b} NestedScope: {text}"
        );

        let (code, text) = run_tlc(
            cfg_scope.path(),
            b,
            &["-postCondition", "Addon!Post", "CfgScope"],
        );
        assert_eq!(code, Some(151), "{b} CfgScope: {text}");
        assert!(
            text.contains("The invariant Hidden specified in the configuration file\nis not defined in the specification."),
            "{b} CfgScope: {text}"
        );

        let (code, text) = run_tlc(
            outside.path(),
            b,
            &["-postCondition", "Addon!P", "PostOutsideConstant"],
        );
        assert_eq!(code, Some(10), "{b} PostOutsideConstant: {text}");
        assert!(
            text.contains("Evaluating postcondition P")
                && text.contains("of module Addon failed.")
                && text.contains(
                    "In evaluation, the identifier Foo is either undefined or not an operator."
                ),
            "{b} PostOutsideConstant: {text}"
        );

        let (code, text) = run_tlc(
            shared.path(),
            b,
            &["-postCondition", "Addon!Post", "SharedDep"],
        );
        assert_eq!(code, Some(0), "{b} SharedDep: {text}");
        assert!(
            text.contains("Model checking completed. No error has been found."),
            "{b} SharedDep: {text}"
        );
    }
}

/// TLC (2026.12.04): `-dfid` never checks a postcondition, so a false cfg POSTCONDITION and a
/// `-postCondition` naming a false operator of another module both finish clean, exit 0 with
/// 2 states generated and 1 distinct, as does one naming an operator that module lacks;
/// TLC still parses the module, so one it cannot find fails, exit 150
#[test]
fn a_depth_first_search_checks_no_postcondition() {
    let dir = tempfile::tempdir().expect("temp dir");
    let d = dir.path();
    crate::support::write_module(
        d,
        "DfidCfgPost",
        "EXTENDS TLC\nVARIABLE x\nInit == x = 0\nNext == UNCHANGED x\nPost == FALSE",
    );
    std::fs::write(
        d.join("DfidCfgPost.cfg"),
        "INIT Init\nNEXT Next\nPOSTCONDITION Post\n",
    )
    .unwrap();
    crate::support::write_module(
        d,
        "DfidExternalPost",
        "EXTENDS TLC\nVARIABLE x\nInit == x = 0\nNext == UNCHANGED x",
    );
    std::fs::write(d.join("DfidExternalPost.cfg"), "INIT Init\nNEXT Next\n").unwrap();
    crate::support::write_module(d, "Ops", "Post == FALSE");
    for b in BACKENDS {
        for args in [
            &["-dfid", "3", "DfidCfgPost"][..],
            &[
                "-dfid",
                "3",
                "-postCondition",
                "Ops!Post",
                "DfidExternalPost",
            ],
            &[
                "-dfid",
                "3",
                "-postCondition",
                "Ops!Missing",
                "DfidExternalPost",
            ],
        ] {
            let (code, text) = crate::support::tlc(d, b, args);
            assert_eq!(code, Some(0), "{b} {args:?}: {text}");
            assert!(
                text.contains("Model checking completed. No error has been found.")
                    && text.contains("2 states generated, 1 distinct states found.")
                    && !text.contains("Postcondition"),
                "{b} {args:?}: {text}"
            );
        }
        let (code, text) = crate::support::tlc(
            d,
            b,
            &[
                "-dfid",
                "3",
                "-postCondition",
                "Nope!Missing",
                "DfidExternalPost",
            ],
        );
        assert_eq!(code, Some(150), "{b}: {text}");
        assert!(
            text.contains("cannot find source file for module Nope")
                && !text.contains("Model checking completed."),
            "{b}: {text}"
        );
    }
}
