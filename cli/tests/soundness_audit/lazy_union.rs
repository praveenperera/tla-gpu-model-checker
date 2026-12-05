//! Enumerating a union TLC leaves unbuilt: `a \cup b` is a built, sorted set only when both
//! operands are written out, mapped or ranges (Tool.java OPCODE_cup reduces only a
//! SetEnumValue or IntervalValue). Otherwise `x' \in a \cup b` walks a SetCupValue, `a`
//! then `b` with repeats, and each repeat is one more generated successor. The generator
//! once counted each member once; a union a definition shares, which TLC builds only once
//! a use compares or counts it, is now refused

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
        // a variable holding a built set beside a set of tuples
        (
            "CupVar",
            spec(
                "CupVar",
                "x, s",
                "Init == x = <<0,0>> /\\ s = {<<1,1>>, <<2,1>>}\nNext == x = <<0,0>> /\\ x' \\in s \\cup ((1..1) \\X (1..1)) /\\ UNCHANGED s",
            ),
            (3, 4, 2),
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
        // a runtime set variable that holds <<1,1>> in one state and omits it in another
        (
            "CupVarDynamic",
            spec(
                "CupVarDynamic",
                "x, s",
                "Init == x = <<0,0>> /\\ s \\in {{<<1,1>>, <<2,1>>}, {<<2,1>>}}\nNext == x = <<0,0>> /\\ x' \\in s \\cup ((1..1) \\X (1..1)) /\\ UNCHANGED s",
            ),
            (6, 7, 2),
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
/// same holds for Init, for a shared union nested inside another union, and for a witness
/// search over `(Lazy, Unknown)` whose operand swap depends on the runtime value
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
