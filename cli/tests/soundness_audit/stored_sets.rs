//! How TLC holds a set a state variable stores: a `SubsetValue`, an interval or a lazy union
//! stays as the action built it, where a filter is listed once TLC fingerprints the state.
//! The generator once found this by walking the spec's text apart from the staging, which
//! missed a write through a LET operator and read the initial value in place of the stored
//! one (a false pass), took an equality in an invariant for a write and lost a set field in
//! a sparse membership (a false violation), and kept a stored filter lazy (a false error)

use serde_json::Value;

use crate::harness::counts;
use crate::support::check_all_modes;

/// The cfg every case here is checked with
const CFG: &str = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\nCONSTANTS\n m = m\n n = n\n t = A_t\n";

/// A module over `VARIABLES v, f` with `CONSTANTS m, n, t` and `body` defining Init, Next
/// and Inv
fn module(name: &str, body: &str) -> String {
    format!(
        "---- MODULE {name} ----\nEXTENDS Integers, Sequences, TLC, FiniteSets\nCONSTANTS m, n, t\nVARIABLES v, f\n{body}\n====\n"
    )
}

/// Asserts `v` reports no error with TLC's `(distinct, generated, depth)`
fn holds(at: &str, code: Option<i32>, v: &Value, want: (u64, u64, u64)) {
    assert_eq!(code, Some(0), "{at}: {v}");
    assert_eq!(v["result"], "ok", "{at}: {v}");
    assert_eq!(counts(v), want, "{at}: {v}");
}

/// TLC 2.19: `Inv is violated` at the second state, `f = {{2}}`, with 2 states generated
/// and 2 distinct. A local operator's `p' = e` sets `f`, which the generator once missed,
/// reading `f` as the cached initial `{{}, {1}}` and passing
#[test]
fn a_write_through_a_local_operator_is_read_back() {
    let dir = tempfile::tempdir().expect("temp dir");
    let body = r"Init == v = 0 /\ f = ((SUBSET {1}) \cap (SUBSET {1}))
Next == v < 1 /\ v' = 1 /\ (LET Put(p, e) == p' = e IN Put(f, {{2}}))
Inv == IF v = 0 THEN TRUE ELSE {1} \in f";
    let name = "LocalSetterStale";
    check_all_modes(dir.path(), name, &module(name, body), CFG, |at, code, v| {
        assert_eq!(code, Some(12), "{at}: {v}");
        assert_eq!(v["result"], "violation", "{at}: {v}");
        assert_eq!(v["violation"]["property"], "Inv", "{at}: {v}");
        let trace = v["trace"].as_array().expect("a trace");
        assert_eq!(trace.len(), 2, "{at}: {v}");
        assert_eq!(trace[0]["tla"]["f"], "{{}, {1}}", "{at}: {v}");
        assert_eq!(trace[1]["tla"]["v"], "1", "{at}: {v}");
        assert_eq!(trace[1]["tla"]["f"], "{{2}}", "{at}: {v}");
    });
}

/// TLC 2.19: no error, 2 distinct states, 2 generated, depth 2. `t.payload = cur` in the
/// invariant writes nothing, so `cur` stays a listed set and its record fits the sparse set
/// of records; the generator once took it for a write, tagged `cur` and found no record
#[test]
fn a_comparison_is_no_write_and_a_set_field_fits_a_sparse_set() {
    let dir = tempfile::tempdir().expect("temp dir");
    let name = "SparseRecordMember";
    let tla = format!(
        "---- MODULE {name} ----\nEXTENDS Integers, FiniteSets\nVARIABLES v, cur, tags\n{}\n====\n",
        r"TypeOK == /\ v \in 0..1
          /\ cur \subseteq 1..13
          /\ tags \subseteq [payload : SUBSET (1..13)]
          /\ Cardinality(tags) <= 1
Init == v = 0 /\ cur = {2} /\ tags = {}
Next == v = 0 /\ v' = 1 /\ UNCHANGED cur /\ tags' = {[payload |-> cur]}
Inv == ([payload |-> cur] \in tags) = (\E t \in tags : t.payload = cur)"
    );
    let cfg = "INIT Init\nNEXT Next\nINVARIANT TypeOK Inv\nCHECK_DEADLOCK FALSE\n";
    check_all_modes(dir.path(), name, &tla, cfg, |at, code, v| {
        holds(at, code, v, (2, 2, 2));
    });
}

/// TLC 2.19: no error, 2 distinct states, 2 generated, depth 2. TLC lists a stored filter
/// when it fingerprints the state (`SetPredValue.convertAndCache`), so `m \notin f` tests
/// the listed subsets rather than `m \in SUBSET {1}`, which the generator once raised
#[test]
fn a_stored_filter_is_listed() {
    let dir = tempfile::tempdir().expect("temp dir");
    let cases = [
        (
            "StoredFilterLazy",
            r"Init == v = 0 /\ f = {i \in SUBSET {1} : TRUE}
Next == v < 1 /\ v' = 1 /\ f' = f
Inv == IF v = 0 THEN TRUE ELSE m \notin f",
        ),
        (
            "StoredFilterBeforeAfter",
            r"Init == v = 0 /\ f = {i \in SUBSET {1} : TRUE}
Next == v < 1 /\ v' = 1 /\ f' = f
Inv == IF v = 0 THEN TRUE ELSE ({1} \in f) /\ m \notin f",
        ),
    ];
    for (name, body) in cases {
        check_all_modes(dir.path(), name, &module(name, body), CFG, |at, code, v| {
            holds(at, code, v, (2, 2, 2));
        });
    }
}

/// TLC 2.19: `Inv is violated` at the second state, `f = {{2}}`, with 2 states generated
/// and 2 distinct. A cfg override (`Alias <- Update`) changes `f' = Alias` from reading `f`
/// to writing `{{2}}`, which must not be marked as keeping `f` even through nested or `LET`
/// aliases
#[test]
fn a_cfg_override_is_not_mistaken_for_a_keep() {
    let dir = tempfile::tempdir().expect("temp dir");
    let cfg =
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\nCONSTANT Alias <- Update\n";
    let cases = [
        (
            "CfgOverrideSetKeep",
            r"Alias == f
Update == {{2}}
Init == v = 0 /\ f = ((SUBSET {1}) \cap (SUBSET {1}))
Next == v < 1 /\ v' = 1 /\ f' = Alias
Inv == IF v = 0 THEN TRUE ELSE {1} \in f",
        ),
        (
            "CfgOverrideTransitiveSetKeep",
            r"Alias == f
Outer == LET g == Alias IN g
Update == {{2}}
Init == v = 0 /\ f = ((SUBSET {1}) \cap (SUBSET {1}))
Next == v < 1 /\ v' = 1 /\ f' = Outer
Inv == IF v = 0 THEN TRUE ELSE {1} \in f",
        ),
    ];
    for (name, body) in cases {
        let tla = format!(
            "---- MODULE {name} ----\nEXTENDS Integers, Sequences, TLC\nVARIABLES v, f\n{body}\n====\n"
        );
        check_all_modes(dir.path(), name, &tla, cfg, |at, code, v| {
            assert_eq!(code, Some(12), "{at}: {v}");
            assert_eq!(v["result"], "violation", "{at}: {v}");
            assert_eq!(v["violation"]["property"], "Inv", "{at}: {v}");
            let trace = v["trace"].as_array().expect("a trace");
            assert_eq!(trace.len(), 2, "{at}: {v}");
            assert_eq!(trace[0]["tla"]["f"], "{{}, {1}}", "{at}: {v}");
            assert_eq!(trace[1]["tla"]["v"], "1", "{at}: {v}");
            assert_eq!(trace[1]["tla"]["f"], "{{2}}", "{at}: {v}");
        });
    }
}

/// A lazy difference of a product stored into a set of sets too wide for a bitset, and
/// tested against it first: the sparse set that packs it lists the difference, as TLC lists
/// it normalizing the set. A sparse set once read a set it held lazily as no member, so the
/// guard `S \notin groups` passed where TLC finds `S` and stutters, generating states TLC
/// does not. TLC 2.19: 22 distinct, 37 generated, depth 3, and with SYMMETRY 7, 17, 3
#[test]
fn a_lazy_difference_is_listed_into_a_sparse_set() {
    let dir = tempfile::tempdir().expect("temp dir");
    let tla = "---- MODULE LazyDiffSparse ----\nEXTENDS Naturals, FiniteSets, TLC\nCONSTANT P\nVARIABLE groups\nCells == P \\X (1..5)\nInit == groups = {}\nNext == /\\ Cardinality(groups) < 2\n        /\\ \\E p \\in P, k \\in 1..2 :\n              LET S == Cells \\ {<<p, k>>, <<p, (k % 5) + 1>>}\n              IN /\\ S \\notin groups\n                 /\\ groups' = groups \\cup {S}\nTypeOK == groups \\subseteq SUBSET Cells\nPerms == Permutations(P)\n====\n";
    let cfg =
        "CONSTANT P = {p1, p2, p3}\nINIT Init\nNEXT Next\nINVARIANT TypeOK\nCHECK_DEADLOCK FALSE\n";
    for (name, cfg, want) in [
        ("LazyDiffSparse", cfg.to_string(), (22, 37, 3)),
        (
            "LazyDiffSparseSym",
            format!("{cfg}SYMMETRY Perms\n"),
            (7, 17, 3),
        ),
    ] {
        let tla = tla.replace("MODULE LazyDiffSparse", &format!("MODULE {name}"));
        check_all_modes(dir.path(), name, &tla, &cfg, |at, code, v| {
            holds(at, code, v, want);
            assert!(
                !v["notes"].to_string().contains("held as handles"),
                "{at}: {v}"
            );
        });
    }
}
