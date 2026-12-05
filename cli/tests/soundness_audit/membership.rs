//! `x \in S` and EXCEPT keys TLC cannot compare: TLC stops on comparing an integer with a
//! string or a Boolean, also inside tuples, records and sets, on testing a value against a
//! described set it has no shape for (a record against a product, a non-set against SUBSET),
//! and on an EXCEPT key that is no integer in a function built on an interval. Each such test
//! once read as FALSE, so an invariant held where TLC stops (exit 75). Where whether TLC stops
//! depends on the order it searches a set in, or on how a function's domain was built, the
//! run stops rather than answer (exit 76)

use std::path::Path;

use serde_json::{Value, json};

use crate::harness::{counts, json, run};
use crate::support::{BACKENDS, arg, write_spec};

/// The exit code and report of checking `Inv` over `VARIABLE v` with `init`, on `backend`
fn check(dir: &Path, name: &str, init: &str, inv: &str, backend: &str) -> (Option<i32>, Value) {
    let tla = format!(
        "---- MODULE {name} ----\nEXTENDS Naturals, Sequences\nCONSTANT M\nVARIABLE v\nInit == {init}\nNext == UNCHANGED v\nInv == {inv}\n====\n"
    );
    let cfg = "CONSTANT M = M\nINIT Init\nNEXT Next\nINVARIANT Inv\n";
    let (spec, conf) = write_spec(dir, name, &tla, cfg);
    let out = run(&[
        "check",
        arg(&spec),
        arg(&conf),
        "--cpu",
        "--cpu-backend",
        backend,
        "--json",
    ]);
    (out.status.code(), json(&out))
}

/// The value of `v` in the first state of the report's trace, as TLA+ text
fn first(v: &Value) -> Value {
    v["trace"][0]["tla"]["v"].clone()
}

/// TLC 2.19 stops (exit 75) on the first initial state, which it names
#[test]
fn membership_tlc_cannot_compare_is_its_error() {
    let dir = tempfile::tempdir().expect("temp dir");
    let cases = [
        // the five cases of issue #52
        ("RecCmp", r"v \in 0..1", r#"[a |-> v] /= [a |-> TRUE]"#, "0"),
        (
            "FsRange",
            r#"v \in {{"a"}, {"a", "b"}}"#,
            r"[i \in {0} |-> 1] \notin [{0} -> v]",
            r#"{"a"}"#,
        ),
        (
            "TupExc",
            r"v \in 0..1",
            r"[[i \in {<<1>>} |-> v] EXCEPT ![<<TRUE>>] = 1] = [i \in {<<1>>} |-> v]",
            "0",
        ),
        (
            "ProdNon",
            r"v \in 0..1",
            r"[a |-> v] \notin (Nat \X Nat \X Nat)",
            "0",
        ),
        (
            "ExcIv",
            r"v \in 0..1",
            r"[[k \in 0..1 |-> v] EXCEPT ![M] = 2] /= <<>>",
            "0",
        ),
        // a listed set of another kind, runtime and constant
        (
            "InStrings",
            r#"v \in {{"a"}, {"a", "b"}}"#,
            r"1 \notin v",
            r#"{"a"}"#,
        ),
        ("InIntSet", r"v \in 0..1", r#""a" \notin {v}"#, "0"),
        (
            "ConstIn",
            r"v \in 0..1",
            r#"v \in 0..1 /\ 1 \notin {"a"}"#,
            "0",
        ),
        ("Interval", r"v \in BOOLEAN", r"v \notin 0..3", "FALSE"),
        ("SetOfSets", r"v \in 0..1", r"v \notin {{1}}", "0"),
        // a tuple whose first members are equal reaches the pair TLC cannot compare
        (
            "Nested",
            r"v \in 0..1",
            r#"<<1, v>> \notin {<<1, "a">>}"#,
            "0",
        ),
        // described sets: a field, a sequence's member, a function's value
        (
            "RecField",
            r"v \in 0..1",
            r#"[a |-> v] \notin [a : {"x"}]"#,
            "0",
        ),
        (
            "SeqMember",
            r"v \in 0..1",
            r#"<<v>> \notin Seq({"a"})"#,
            "0",
        ),
        ("NotSeq", r"v \in 0..1", r"v \notin Seq(Nat)", "0"),
        ("NotRecord", r"v \in 0..1", r"<<v>> \notin [a : Nat]", "0"),
        ("NotSet", r"v \in 0..1", r"<<v>> \notin SUBSET {1}", "0"),
        // a sequence's domain 1..1 against a domain of strings
        (
            "SeqDomain",
            r"v \in {<<1>>, <<1, 2>>}",
            r#"v \notin [{"a"} -> Nat]"#,
            "<<1>>",
        ),
        // a function built on an empty interval still takes its key for an integer
        (
            "ExcEmpty",
            r"v \in 0..1",
            r"[[i \in 1..0 |-> v] EXCEPT ![M] = 1] = <<>>",
            "0",
        ),
    ];
    for b in BACKENDS {
        for (name, init, inv, state) in cases {
            let (code, v) = check(dir.path(), name, init, inv, b);
            assert_eq!(code, Some(75), "{name} {b}: {v}");
            assert_eq!(v["result"], "error", "{name} {b}: {v}");
            assert_eq!(first(&v), json!(state), "{name} {b}: {v}");
        }
    }
}

/// The same errors in an invariant of constants alone, which TLC raises before it reports
/// any state, as the generator does folding it
#[test]
fn membership_tlc_cannot_compare_constants_is_its_error() {
    let dir = tempfile::tempdir().expect("temp dir");
    let cases = [
        ("ConstNested", r#"<<1, 2>> \notin {<<1, "a">>}"#),
        ("ConstNotSeq", r"1 \notin Seq(Nat)"),
        ("ConstNotRecord", r"<<1>> \notin [a : Nat]"),
        ("ConstNotSet", r"<<1>> \notin SUBSET {1}"),
        ("ConstNotString", r"1 \notin STRING"),
    ];
    for b in BACKENDS {
        for (name, inv) in cases {
            let (code, v) = check(dir.path(), name, "v = 0", inv, b);
            assert_eq!(code, Some(75), "{name} {b}: {v}");
            assert_eq!(v["result"], "error", "{name} {b}: {v}");
            assert_eq!(v["trace"], Value::Null, "{name} {b}: {v}");
            let msg = v["error"]["message"].as_str().unwrap_or_default();
            assert!(msg.contains("raises TLC's error"), "{name} {b}: {v}");
        }
    }
}

/// TLC finds each of these FALSE without stopping (exit 0, 1 or 2 initial states)
#[test]
fn membership_tlc_can_compare_raises_nothing() {
    let dir = tempfile::tempdir().expect("temp dir");
    let cases = [
        // a tuple of another length, and a record with other fields
        (
            "TupleLen",
            r"v \in 0..1",
            r"<<v>> \notin (Nat \X Nat)",
            (2, 4, 1),
        ),
        (
            "Fields",
            r"v \in 0..1",
            r"[a |-> v] \notin [b : Nat]",
            (2, 4, 1),
        ),
        // an untyped model value is unequal to anything else
        ("ModelProduct", "v = 0", r"M \notin Nat \X Nat", (1, 2, 1)),
        ("ModelRecords", "v = 0", r"M \notin [a : Nat]", (1, 2, 1)),
        (
            "ModelFunctions",
            "v = 0",
            r"M \notin [{1} -> Nat]",
            (1, 2, 1),
        ),
        ("ModelSeq", "v = 0", r"M \notin Seq(Nat)", (1, 2, 1)),
        (
            "ModelRuntimeProduct",
            r"v \in 0..1",
            r"M \notin ({v} \X Nat) /\ M \notin [a : {v}]",
            (2, 4, 1),
        ),
        // TLC stops at a tuple's first member outside, and tests a function's values only
        // where the domains are equal
        (
            "FirstOutside",
            r"v \in {<<1>>, <<1, 2>>}",
            r#"v \notin ({0} \X {"a"})"#,
            (2, 4, 1),
        ),
        (
            "OtherDomain",
            r"v \in 0..1",
            r#"[i \in {0} |-> v] \notin [{v + 1} -> {"a"}]"#,
            (2, 4, 1),
        ),
        (
            "ModelIn",
            "v = 0",
            r"1 \notin {M} /\ M \notin {1}",
            (1, 2, 1),
        ),
        // tuples that differ before the pair TLC cannot compare, or in length
        (
            "FirstDiffers",
            "v = 0",
            r#"<<2, "a">> \notin {<<1, 2>>}"#,
            (1, 2, 1),
        ),
        (
            "Longer",
            "v = 0",
            r#"<<1, 2, 3>> \notin {<<1, "a">>}"#,
            (1, 2, 1),
        ),
        ("EmptySet", "v = 0", r"{} \notin {{1}}", (1, 2, 1)),
        // a function on 1..2 is a pair; the empty tuple is the empty record
        (
            "FcnPair",
            "v = 0",
            r"[x \in {1, 2} |-> 0] \in Nat \X Nat",
            (1, 2, 1),
        ),
        ("EmptyRecord", "v = 0", r"<<>> \notin [a : Nat]", (1, 2, 1)),
        // a function on a listed set finds a model value outside its domain
        (
            "ExcListed",
            r"v \in 0..1",
            r"[[k \in {0, 1} |-> v] EXCEPT ![M] = 2] /= <<>>",
            (2, 4, 1),
        ),
    ];
    for b in BACKENDS {
        for (name, init, inv, want) in cases {
            let (code, v) = check(dir.path(), name, init, inv, b);
            assert_eq!(code, Some(0), "{name} {b}: {v}");
            assert_eq!(v["result"], "ok", "{name} {b}: {v}");
            assert_eq!(counts(&v), want, "{name} {b}: {v}");
        }
    }
}

/// Whether TLC stops here depends on what the generator cannot see: the order TLC searches a
/// set of mixed kinds in (TLC passes `1 \in {1, "a"}`, a literal it searches in the order
/// written, and stops on `"a" \notin {1, M}`), or whether a variable's function was built on
/// an interval (TLC stops). The run stops rather than answer either way (exit 76)
#[test]
fn membership_tlc_decides_by_its_order_stops_the_run() {
    let dir = tempfile::tempdir().expect("temp dir");
    let cases = [
        ("Mixed", "v = 0", r#"1 \in {1, "a"}"#),
        ("MixedModel", "v = 0", r#""a" \notin {1, M}"#),
        (
            "ExcVariable",
            r"v \in {[k \in 0..1 |-> 1], [k \in 0..1 |-> 2]}",
            r"[v EXCEPT ![M] = 2] = v",
        ),
    ];
    for b in BACKENDS {
        for (name, init, inv) in cases {
            let (code, v) = check(dir.path(), name, init, inv, b);
            assert_eq!(code, Some(76), "{name} {b}: {v}");
            assert_eq!(v["result"], "error", "{name} {b}: {v}");
        }
    }
}

/// Checks a full spec across both CPU backends and exact, compact, and spilled storage modes
fn check_all_modes(
    dir: &Path,
    name: &str,
    tla: &str,
    cfg: &str,
    mut assert_case: impl FnMut(&str, Option<i32>, &Value),
) {
    let (spec, conf) = write_spec(dir, name, tla, cfg);
    let spill = dir.join(format!("spill-{name}"));
    let spill_s = arg(&spill).to_string();
    let modes: [(&str, &[&str]); 3] = [
        ("exact", &[]),
        ("compact", &["--compact", "16"]),
        (
            "spill",
            &["--compact", "16", "--spill", &spill_s, "--spill-ram", "0"],
        ),
    ];
    for backend in BACKENDS {
        for (label, extra) in modes {
            if label == "spill" {
                // each spilling run starts from an empty directory
                let _ = std::fs::remove_dir_all(&spill);
            }
            let mut args = vec![
                "check",
                arg(&spec),
                arg(&conf),
                "--cpu",
                "--cpu-backend",
                backend,
                "--json",
            ];
            args.extend_from_slice(extra);
            let out = run(&args);
            let v = json(&out);
            let at = format!("{name} {backend} {label}");
            assert_case(&at, out.status.code(), &v);
        }
    }
}

/// TLC has no untyped-model-value exemption for `SUBSET`: testing `M` against a runtime
/// powerset stops with exit 75, whether the base is a literal `{v}` or a variable `v`
#[test]
fn runtime_powerset_rejects_untyped_model_value() {
    let dir = tempfile::tempdir().expect("temp dir");
    let cases = [
        (
            "ModelRuntimeSubset",
            r"v \in 0..1",
            r"M \notin SUBSET {v}",
            "0",
        ),
        (
            "ModelRuntimeBase",
            r"v \in {{0}, {1}}",
            r"M \notin SUBSET v",
            "{0}",
        ),
    ];
    for (name, init, inv, state) in cases {
        let tla = format!(
            "---- MODULE {name} ----\nEXTENDS Naturals, Sequences\nCONSTANT M\nVARIABLE v\nInit == {init}\nNext == UNCHANGED v\nInv == {inv}\n====\n"
        );
        let cfg = "CONSTANT M = M\nINIT Init\nNEXT Next\nINVARIANT Inv\n";
        check_all_modes(dir.path(), name, &tla, cfg, |at, code, v| {
            assert_eq!(code, Some(75), "{at}: {v}");
            assert_eq!(v["result"], "error", "{at}: {v}");
            assert_eq!(first(v), json!(state), "{at}: {v}");
        });
    }
    // enum holding M and {0}: guarded away from M passes, reaching M stops with exit 75
    let guarded_tla = "---- MODULE EnumRuntimeSubsetGuarded ----\nEXTENDS Naturals, Sequences\nCONSTANT M\nVARIABLE v, w\nInit == v \\in {M, {0}} /\\ w \\in 0..1\nNext == UNCHANGED <<v, w>>\nTypeOK == v \\in {M, {0}} /\\ w \\in 0..1\nInv == (v = {0}) => v \\in SUBSET {0, w}\n====\n";
    let cfg = "CONSTANT M = M\nINIT Init\nNEXT Next\nINVARIANT TypeOK\nINVARIANT Inv\n";
    check_all_modes(
        dir.path(),
        "EnumRuntimeSubsetGuarded",
        guarded_tla,
        cfg,
        |at, code, v| {
            assert_eq!(code, Some(0), "{at}: {v}");
            assert_eq!(v["result"], "ok", "{at}: {v}");
            assert_eq!(counts(v), (4, 8, 1), "{at}: {v}");
        },
    );
    let reached_tla = "---- MODULE EnumRuntimeSubsetReached ----\nEXTENDS Naturals, Sequences\nCONSTANT M\nVARIABLE v, w\nInit == v \\in {M, {0}} /\\ w \\in 0..1\nNext == UNCHANGED <<v, w>>\nTypeOK == v \\in {M, {0}} /\\ w \\in 0..1\nInv == (v = M) => v \\notin SUBSET {0, w}\n====\n";
    check_all_modes(
        dir.path(),
        "EnumRuntimeSubsetReached",
        reached_tla,
        cfg,
        |at, code, v| {
            assert_eq!(code, Some(75), "{at}: {v}");
            assert_eq!(v["result"], "error", "{at}: {v}");
            assert_eq!(first(v), json!("M"), "{at}: {v}");
        },
    );
}

/// Checks raised by an unreached member of an enum variable must stay guarded by that enum's
/// tag so valid states do not stop on a member the state does not hold
#[test]
fn runtime_membership_guards_unreached_enum_members() {
    let dir = tempfile::tempdir().expect("temp dir");
    let cfg = "CONSTANT M = M\nINIT Init\nNEXT Next\nINVARIANT Inv\nINVARIANT TypeOK\n";
    let cases = [
        (
            "EnumGuard",
            "---- MODULE EnumGuard ----\nEXTENDS Naturals, Sequences\nCONSTANT M\nVARIABLE v\nInit == v \\in {M, 1}\nNext == UNCHANGED v\nTypeOK == v \\in {M, 1}\nInv == (v = M) => v \\notin ({v} \\X Nat)\n====\n",
            (2, 4, 1),
        ),
        (
            "ActionEnumGuard",
            "---- MODULE ActionEnumGuard ----\nEXTENDS Naturals, Sequences\nCONSTANT M\nVARIABLE v\nInit == v = M\nNext == v' = 1\nTypeOK == v \\in {M, 1}\nInv == (v = M) => v \\notin ({v} \\X Nat)\n====\n",
            (2, 3, 2),
        ),
    ];
    for (name, tla, want) in cases {
        check_all_modes(dir.path(), name, tla, cfg, |at, code, v| {
            assert_eq!(code, Some(0), "{at}: {v}");
            assert_eq!(v["result"], "ok", "{at}: {v}");
            assert_eq!(counts(v), want, "{at}: {v}");
        });
    }
}

/// The empty packed sequence is the empty record in TLC, outside a nonempty record set
/// without error; only a reached nonempty sequence stops with exit 75
#[test]
fn runtime_record_set_handles_packed_sequences_by_length() {
    let dir = tempfile::tempdir().expect("temp dir");
    let cfg = "CONSTANT M = M\nINIT Init\nNEXT Next\nINVARIANT Inv\n";
    let guarded = "---- MODULE EnumTupleGuard ----\nEXTENDS Naturals, Sequences\nCONSTANT M\nVARIABLE v\nInit == v \\in {<<>>, <<1>>}\nNext == UNCHANGED v\nInv == Len(v) = 0 => v \\notin [a : {v}]\n====\n";
    check_all_modes(dir.path(), "EnumTupleGuard", guarded, cfg, |at, code, v| {
        assert_eq!(code, Some(0), "{at}: {v}");
        assert_eq!(v["result"], "ok", "{at}: {v}");
        assert_eq!(counts(v), (2, 4, 1), "{at}: {v}");
    });
    let unguarded = "---- MODULE SeqNonemptyRuntimeRecSet ----\nEXTENDS Naturals, Sequences\nCONSTANT M\nVARIABLE v\nInit == v \\in {<<>>, <<1>>}\nNext == UNCHANGED v\nInv == v \\notin [a : {v}]\n====\n";
    check_all_modes(
        dir.path(),
        "SeqNonemptyRuntimeRecSet",
        unguarded,
        cfg,
        |at, code, v| {
            assert_eq!(code, Some(75), "{at}: {v}");
            assert_eq!(v["result"], "error", "{at}: {v}");
            assert_eq!(first(v), json!("<<1>>"), "{at}: {v}");
        },
    );
}
