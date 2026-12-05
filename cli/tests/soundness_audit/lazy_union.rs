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
/// invariant counts it first: warpspec cannot follow that, so it stops with exit 1
#[test]
fn a_shared_unbuilt_union_is_refused() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let (tla, cfg) = write_spec(
        dir.path(),
        "CupShared",
        &spec(
            "CupShared",
            "x",
            "S == {<<1,1>>,<<3,3>>} \\cup ((1..2) \\X (1..1))\nInit == x = <<0,0>>\nNext == x = <<0,0>> /\\ x' \\in S",
        ),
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
        assert_eq!(out.status.code(), Some(1), "{backend}: {v}");
        assert_eq!(v["error"]["kind"], "generation", "{backend}: {v}");
    }
}
