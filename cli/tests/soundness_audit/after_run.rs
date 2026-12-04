//! What TLC evaluates as it computes the states and once the check is done comes in TLC's
//! order: a `_POSSIBLE` predicate that fails on an initial state is TLC's error there, before
//! a PROPERTY that state breaks or an error the search meets later; one that fails on a
//! successor is refused rather than hidden behind Next's later error; and a POSTCONDITION
//! reads the files as the ASSUMEs left them on disk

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
