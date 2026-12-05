//! Enumerating a union TLC leaves unbuilt: `a \cup b` is a built, sorted set only when both
//! operands are written out, mapped or ranges (Tool.java OPCODE_cup reduces only a
//! SetEnumValue or IntervalValue). Otherwise `x' \in a \cup b` walks a SetCupValue, `a`
//! then `b` with repeats, and each repeat is one more generated successor. The generator
//! once counted each member once. It once also evaluated each operand a second time to
//! list it, which reran its effects, and it lost the repeats of a union a call, IF, filter
//! or difference returns. A union a definition shares, which TLC builds only once a use
//! compares or counts it, and one whose order depends on a variable's set are refused

use crate::harness::{counts, json, run};
use crate::support::{BACKENDS, arg, write_spec};

fn spec(name: &str, vars: &str, defs: &str) -> String {
    format!("---- MODULE {name} ----\nEXTENDS Naturals\nVARIABLES {vars}\n{defs}\n====\n")
}

/// TLC 2026.11.28's generated and distinct counts
#[test]
fn an_unbuilt_union_counts_its_repeats_as_tlc_does() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let cases = [
        // <<1,1>> is in both operands: 4 successors, 1 initial state
        (
            "CupEnum",
            spec(
                "CupEnum",
                "x",
                "Init == x = <<0,0>>\nNext == x = <<0,0>> /\\ x' \\in {<<1,1>>,<<3,3>>} \\cup ((1..2) \\X (1..1))",
            ),
            (4, 5, 2),
        ),
        // two built operands: TLC builds the union, so <<1,1>> is met once
        (
            "CupBuilt",
            spec(
                "CupBuilt",
                "x, s",
                "Init == x = <<0,0>> /\\ s = {<<1,1>>, <<2,1>>}\nNext == x = <<0,0>> /\\ x' \\in s \\cup {<<1,1>>} /\\ UNCHANGED s",
            ),
            (3, 3, 2),
        ),
    ];
    for (name, tla, want) in cases {
        let (tla, cfg) = write_spec(
            dir.path(),
            name,
            &tla,
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
        );
        for backend in BACKENDS {
            let out = run(&[
                "check",
                arg(&tla),
                arg(&cfg),
                "--cpu",
                "--cpu-backend",
                backend,
                "--json",
            ]);
            let v = json(&out);
            assert_eq!(out.status.code(), Some(0), "{name} {backend}: {v}");
            assert_eq!(counts(&v), want, "{name} {backend}: {v}");
        }
    }
}

/// TLC generates 5 here, as nothing compares S before Next enumerates it, but 4 once an
/// invariant counts it first: warpspec cannot follow that, so it stops with exit 1. The
/// same holds for Init and for a shared union nested inside another union. A variable's set
/// beside a set of tuples is refused too, in a search for a witness or not: TLC puts it
/// first only where the run holds it built, which decides the trace and which error a
/// witness search meets first (TLC 2026.11.28 meets `<<5,5>>` first in `NestedWitness` and
/// stops with exit 75; a variable holding a set of tuples would put it last)
#[test]
fn a_shared_or_ambiguous_unbuilt_union_is_refused() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let cases = [
        (
            "CupShared",
            spec(
                "CupShared",
                "x",
                "S == {<<1,1>>,<<3,3>>} \\cup ((1..2) \\X (1..1))\nInit == x = <<0,0>>\nNext == x = <<0,0>> /\\ x' \\in S",
            ),
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
        ),
        (
            "CupSharedInit",
            spec(
                "CupSharedInit",
                "x",
                "S == {<<1,1>>,<<3,3>>} \\cup ((1..2) \\X (1..1))\nInit == x \\in S\nNext == UNCHANGED x",
            ),
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
        ),
        (
            "CupSharedNested",
            spec(
                "CupSharedNested",
                "x",
                "S == {<<1,1>>,<<3,3>>} \\cup ((1..2) \\X (1..1))\nInit == x = <<0,0>>\nNext == x = <<0,0>> /\\ x' \\in S \\cup {<<5,5>>}",
            ),
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
        ),
        (
            "CupVar",
            spec(
                "CupVar",
                "x, s",
                "Init == x = <<0,0>> /\\ s = {<<1,1>>, <<2,1>>}\nNext == x = <<0,0>> /\\ x' \\in s \\cup ((1..1) \\X (1..1)) /\\ UNCHANGED s",
            ),
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
        ),
        (
            "CupVarDynamic",
            spec(
                "CupVarDynamic",
                "x, s",
                "Init == x = <<0,0>> /\\ s \\in {{<<1,1>>, <<2,1>>}, {<<2,1>>}}\nNext == x = <<0,0>> /\\ x' \\in s \\cup ((1..1) \\X (1..1)) /\\ UNCHANGED s",
            ),
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
        ),
        // the variable's set sits inside an inner union the outer one encloses
        (
            "NestedWitness",
            spec(
                "NestedWitness",
                "x, s",
                "Init == x = <<0,0>> /\\ s = {<<5,5>>}\nNext == UNCHANGED <<x,s>>\nInv == ENABLED (x' \\in (((0..0) \\X (0..0)) \\cup s) \\cup ((9..9) \\X (9..9))\n                /\\ IF x' = <<0,0>> THEN TRUE ELSE <<TRUE>>[5]\n                /\\ UNCHANGED s)",
            ),
            "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
        ),
        (
            "EnCupLazyUnknown",
            spec(
                "EnCupLazyUnknown",
                "x, s",
                "Init == x = <<0,0>> /\\ s = {<<5,5>>}\nNext == UNCHANGED <<x, s>>\nInv == ENABLED (x' \\in ((0..0) \\X (0..0)) \\cup s /\\ x' = <<0,0>> /\\ UNCHANGED s)",
            ),
            "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
        ),
    ];
    for (name, tla, cfg_src) in cases {
        let (tla, cfg) = write_spec(dir.path(), name, &tla, cfg_src);
        for backend in BACKENDS {
            let out = run(&[
                "check",
                arg(&tla),
                arg(&cfg),
                "--cpu",
                "--cpu-backend",
                backend,
                "--json",
            ]);
            let v = json(&out);
            assert_eq!(out.status.code(), Some(1), "{name} {backend}: {v}");
            assert_eq!(v["error"]["kind"], "generation", "{name} {backend}: {v}");
        }
    }
}

/// Init counts every initial state TLC's getInitStates produces (including repeats from
/// lazy unions and overlapping disjuncts) while keeping distinct states once, and folds
/// guards once all variables are assigned. Checked against TLC 2026.11.28 across exact,
/// `--compact` and `--spill`
#[test]
fn init_over_an_unbuilt_union_matches_tlc_across_storage_modes() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let cases = [
        (
            "InitCup",
            spec(
                "InitCup",
                "x",
                "Init == x \\in {<<1,1>>,<<3,3>>} \\cup ((1..2) \\X (1..1))\nNext == UNCHANGED x",
            ),
            (3, 7, 1),
        ),
        (
            "InitCupRev",
            spec(
                "InitCupRev",
                "x",
                "Init == x \\in ((1..2) \\X (1..1)) \\cup {<<1,1>>,<<3,3>>}\nNext == UNCHANGED x",
            ),
            (3, 7, 1),
        ),
        (
            "InitDisj",
            spec(
                "InitDisj",
                "x",
                "Init == (x \\in 0..1) \\/ (x \\in 1..2)\nNext == UNCHANGED x",
            ),
            (3, 7, 1),
        ),
        (
            "InitGuardAfterAll",
            spec(
                "InitGuardAfterAll",
                "x",
                "Init == x \\in 0..1 /\\ (x = 0 \\/ x = 0)\nNext == UNCHANGED x",
            ),
            (1, 2, 1),
        ),
    ];
    for (name, tla, want) in cases {
        let (tla, cfg) = write_spec(
            dir.path(),
            name,
            &tla,
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
        );
        let spill = dir.path().join(format!("spill-{name}"));
        let spill = arg(&spill).to_string();
        let modes: [&[&str]; 3] = [
            &[],
            &["--compact", "16", "--skip-liveness"],
            &[
                "--compact",
                "16",
                "--slots",
                "64",
                "--spill",
                &spill,
                "--spill-ram",
                "0",
                "--skip-liveness",
            ],
        ];
        for backend in BACKENDS {
            for (i, mode) in modes.iter().enumerate() {
                let mut args = vec![
                    "check",
                    arg(&tla),
                    arg(&cfg),
                    "--cpu",
                    "--cpu-backend",
                    backend,
                    "--json",
                ];
                args.extend_from_slice(mode);
                let out = run(&args);
                let v = json(&out);
                assert_eq!(out.status.code(), Some(0), "{name} {backend} mode {i}: {v}");
                assert_eq!(counts(&v), want, "{name} {backend} mode {i}: {v}");
            }
        }
    }
}

/// TLC's OPCODE_cup puts a built right operand before a lazy left operand (`val2.cup(val1)`),
/// so ENABLED over `((0..0) \X (0..0)) \cup {<<5,5>>,<<6,6>>}` tries `<<5,5>>` first and
/// raises TLC's evaluation error (exit 75). Checked against TLC 2026.11.28
#[test]
fn enabled_over_an_unbuilt_union_follows_tlc_operand_order() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let cases = [
        // (Lazy, Built) -> Built {<<5,5>>, <<6,6>>} first -> hits <<TRUE>>[5] -> exit 75
        (
            "EnCupSwapErr",
            spec(
                "EnCupSwapErr",
                "x",
                "Init == x = <<0,0>>\nNext == UNCHANGED x\nInv == ENABLED (x' \\in ((0..0) \\X (0..0)) \\cup {<<5,5>>,<<6,6>>} /\\ IF x' = <<0,0>> THEN TRUE ELSE <<TRUE>>[5])",
            ),
            75,
            None,
        ),
        // (Built, Lazy) -> Built {<<0,0>>, <<6,6>>} first -> witness <<0,0>> -> exit 0
        (
            "EnCupBuiltFirstHit",
            spec(
                "EnCupBuiltFirstHit",
                "x",
                "Init == x = <<0,0>>\nNext == UNCHANGED x\nInv == ENABLED (x' \\in {<<0,0>>,<<6,6>>} \\cup ((5..5) \\X (5..5)) /\\ IF x' = <<0,0>> THEN TRUE ELSE <<TRUE>>[5])",
            ),
            0,
            Some((1, 2, 1)),
        ),
        // (Lazy, Lazy) -> left (0..0) \X (0..0) first -> witness <<0,0>> -> exit 0
        (
            "EnCupLazyLazyHit",
            spec(
                "EnCupLazyLazyHit",
                "x",
                "Init == x = <<0,0>>\nNext == UNCHANGED x\nInv == ENABLED (x' \\in ((0..0) \\X (0..0)) \\cup ((5..5) \\X (5..5)) /\\ IF x' = <<0,0>> THEN TRUE ELSE <<TRUE>>[5])",
            ),
            0,
            Some((1, 2, 1)),
        ),
        // nested: (Lazy, Built) puts {<<3,3>>} before ({<<1,1>>} \cup ((2..2) \X (2..2))) -> exit 75
        (
            "EnCupNestedSwapErr",
            spec(
                "EnCupNestedSwapErr",
                "x",
                "Init == x = <<0,0>>\nNext == UNCHANGED x\nInv == ENABLED (x' \\in ({<<1,1>>} \\cup ((2..2) \\X (2..2))) \\cup {<<3,3>>} /\\ IF x' = <<1,1>> THEN TRUE ELSE <<TRUE>>[5])",
            ),
            75,
            None,
        ),
    ];
    for (name, tla, want_exit, want_counts) in cases {
        let (tla, cfg) = write_spec(
            dir.path(),
            name,
            &tla,
            "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
        );
        for backend in BACKENDS {
            let out = run(&[
                "check",
                arg(&tla),
                arg(&cfg),
                "--cpu",
                "--cpu-backend",
                backend,
                "--json",
            ]);
            let v = json(&out);
            assert_eq!(out.status.code(), Some(want_exit), "{name} {backend}: {v}");
            if let Some(want) = want_counts {
                assert_eq!(counts(&v), want, "{name} {backend}: {v}");
            }
        }
    }
}

/// The storage modes a check runs under: exact, `--compact` and `--spill`, the spill
/// directory under `dir`
fn modes(dir: &std::path::Path, name: &str) -> [Vec<String>; 3] {
    let spill = dir.join(format!("spill-{name}"));
    let compact = ["--compact", "16", "--skip-liveness"].map(String::from);
    let mut spilled: Vec<String> = ["--compact", "16", "--slots", "64", "--spill"]
        .map(String::from)
        .to_vec();
    spilled.push(arg(&spill).to_string());
    spilled.extend(["--spill-ram", "0", "--skip-liveness"].map(String::from));
    [Vec::new(), compact.to_vec(), spilled]
}

/// `name` checked on `backend` with the extra arguments `extra`, as JSON
fn check(
    tla: &std::path::Path,
    cfg: &std::path::Path,
    backend: &str,
    extra: &[String],
) -> (Option<i32>, serde_json::Value) {
    let mut args = vec![
        "check",
        arg(tla),
        arg(cfg),
        "--cpu",
        "--cpu-backend",
        backend,
        "--json",
    ];
    args.extend(extra.iter().map(String::as_str));
    let out = run(&args);
    (out.status.code(), json(&out))
}

/// TLC evaluates each operand of a union once: the left one reads register 0 before the
/// right one writes it, so `Init` holds `<<0,0>>` and `<<1,0>>`. Evaluating an operand
/// again after the other wrote the register once listed `<<1,0>>` twice, which passed an
/// invariant TLC fails and dropped the state a guard keeps. TLC 2026.11.28: exit 12 with
/// `x = <<0,0>>`, and 2 generated, 1 distinct. A model that writes a register stops under
/// `--compact` and `--spill`, which check invariants apart from Next
#[test]
fn a_union_operand_is_evaluated_once() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let defs = "ASSUME TLCSet(0, 0)\nInit == x \\in {<<TLCGet(0),0>>} \\cup (((IF TLCSet(0,1) THEN 1 ELSE 2)..1) \\X (0..0))";
    let module = |name: &str, init: &str, inv: &str| {
        format!(
            "---- MODULE {name} ----\nEXTENDS Naturals, TLC\nVARIABLES x\n{defs}{init}\n{inv}Next == UNCHANGED x\n====\n"
        )
    };
    let (tla, cfg) = write_spec(
        dir.path(),
        "InitUnionReplayInvariant",
        &module("InitUnionReplayInvariant", "", "Inv == x # <<0,0>>\n"),
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nINVARIANT Inv\n",
    );
    for backend in BACKENDS {
        for (i, mode) in modes(dir.path(), "InitUnionReplayInvariant")
            .iter()
            .enumerate()
        {
            let (code, v) = check(&tla, &cfg, backend, mode);
            if i > 0 {
                assert_eq!(code, Some(1), "mode {i} {backend}: {v}");
                continue;
            }
            assert_eq!(code, Some(12), "{backend}: {v}");
            assert_eq!(v["trace"][0]["tla"]["x"], "<<0, 0>>", "{backend}: {v}");
        }
    }
    let (tla, cfg) = write_spec(
        dir.path(),
        "InitUnionReplayGuard",
        &module("InitUnionReplayGuard", "\n        /\\ x = <<0,0>>", ""),
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
    );
    for backend in BACKENDS {
        let (code, v) = check(&tla, &cfg, backend, &[]);
        assert_eq!(code, Some(0), "{backend}: {v}");
        assert_eq!(counts(&v), (1, 2, 1), "{backend}: {v}");
    }
}

/// `R(0)` is a call whose body is a set written out, which TLC builds, so OPCODE_cup puts it
/// before the set of tuples to its left and Init meets `<<0,0>>` first. A call once counted
/// as a set of unknown form, listed left operand first, which reported `<<5,5>>`. TLC
/// 2026.11.28: exit 12 with `x = <<0,0>>`
#[test]
fn a_called_built_operand_comes_first_in_every_storage_mode() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let (tla, cfg) = write_spec(
        dir.path(),
        "InitUnknownOrder",
        &spec(
            "InitUnknownOrder",
            "x",
            "R(k) == {<<k,k>>}\nInit == x \\in ((5..5) \\X (5..5)) \\cup R(0)\nInv == x = <<1,1>>\nNext == UNCHANGED x",
        ),
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nINVARIANT Inv\n",
    );
    for backend in BACKENDS {
        for (i, mode) in modes(dir.path(), "InitUnknownOrder").iter().enumerate() {
            let (code, v) = check(&tla, &cfg, backend, mode);
            assert_eq!(code, Some(12), "mode {i} {backend}: {v}");
            assert_eq!(
                v["trace"][0]["tla"]["x"], "<<0, 0>>",
                "mode {i} {backend}: {v}"
            );
        }
    }
}

/// A union TLC leaves unbuilt keeps its repeats when a call returns it, an IF takes it, or a
/// filter or difference wraps it (SetCupValue, SetPredValue and SetDiffValue enumerate their
/// set's members as it yields them): `<<1,1>>` is in both operands, so each Next makes two
/// successors of it. TLC 2026.11.28: 3 generated, 2 distinct, depth 2, and for the call in
/// Init, 7 generated, 3 distinct, depth 1
#[test]
fn a_wrapped_unbuilt_union_keeps_its_repeats() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let next = |set: &str| format!("Init == x = <<0,0>>\nNext == x = <<0,0>> /\\ x' \\in {set}");
    let cases = [
        (
            "UnionCall",
            format!(
                "S(k) == {{<<k,k>>}} \\cup ((k..k) \\X (k..k))\n{}",
                next("S(1)")
            ),
            (2, 3, 2),
        ),
        (
            "UnionIf",
            next("(IF x = <<0,0>> THEN {<<1,1>>} \\cup ((1..1) \\X (1..1)) ELSE {})"),
            (2, 3, 2),
        ),
        (
            "UnionFiltered",
            next("{t \\in {<<1,1>>} \\cup ((1..1) \\X (1..1)) : TRUE}"),
            (2, 3, 2),
        ),
        (
            "UnionDiff",
            next("(({<<1,1>>} \\cup ((1..1) \\X (1..1))) \\ {<<3,3>>})"),
            (2, 3, 2),
        ),
        (
            "OrderInit",
            "S(k) == {<<k,k>>,<<3,3>>} \\cup ((1..2) \\X (1..1))\nInit == x \\in S(1)\nNext == UNCHANGED x"
                .to_string(),
            (3, 7, 1),
        ),
    ];
    for (name, defs, want) in cases {
        let (tla, cfg) = write_spec(
            dir.path(),
            name,
            &spec(name, "x", &defs),
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
        );
        for backend in BACKENDS {
            for (i, mode) in modes(dir.path(), name).iter().enumerate() {
                let (code, v) = check(&tla, &cfg, backend, mode);
                assert_eq!(code, Some(0), "{name} mode {i} {backend}: {v}");
                assert_eq!(counts(&v), want, "{name} mode {i} {backend}: {v}");
            }
        }
    }
}
