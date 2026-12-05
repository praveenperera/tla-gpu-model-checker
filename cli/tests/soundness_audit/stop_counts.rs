//! The totals TLC prints where a search stops: the states generated, found and left on the
//! queue up to the failing event and the depth searched, not those of the level it stopped in
//! as it started. A composition's intermediate states count as generated, a new state that
//! fails an invariant counts as found but never queued, and a successor whose evaluation
//! raises TLC's error is never generated. The search reports them in memory, in the compact
//! set and spilled, and beside a liveness pass, in `check --json` and as `warpspec tlc`

use std::path::Path;
use std::process::Command;

use serde_json::{Value, json};

use crate::harness::{cache_dir, generator, json, run, stdout};
use crate::support::{BACKENDS, arg, write_spec};

/// A spec, its cfg's checks, and TLC 2.19's answer with one worker (`-Dtlc2.tool.impl.Tool.
/// cdot=true` for `\cdot`): exit code, (generated, distinct, queue, depth) and the trace's x
struct Case {
    name: &'static str,
    next: &'static str,
    init: &'static str,
    checks: &'static str,
    exit: i32,
    totals: (u64, u64, u64, u64),
    trace: &'static [i64],
}

const CASES: [Case; 6] = [
    // A's states 1 and 2 are generated in the composition; B takes x = 2 to 5, which fails
    Case {
        name: "CdotRestGuard",
        init: "x = 0",
        next: r"IF x = 0 THEN ((x' \in 1..2) \cdot (x' = x + 3)) /\ x' # 1 ELSE UNCHANGED x",
        checks: "INVARIANT Inv\n",
        exit: 12,
        totals: (3, 2, 0, 2),
        trace: &[0, 5],
    },
    // C's x = 3 fails after the composition's x = 4 is found and queued
    Case {
        name: "CdotOrTail",
        init: "x = 0",
        next: r"IF x = 0 THEN (((x' = 1 \/ x' = 2) \cdot (x' = x + 2)) \/ x' = 3) /\ x' # 1 ELSE UNCHANGED x",
        checks: "INVARIANT Inv\n",
        exit: 12,
        totals: (4, 3, 1, 2),
        trace: &[0, 3],
    },
    // x = 4 is found and queued before x = 5 fails
    Case {
        name: "PlainTwo",
        init: "x = 0",
        next: r"IF x = 0 THEN x' \in {4, 6} ELSE UNCHANGED x",
        checks: "INVARIANT InvSix\n",
        exit: 12,
        totals: (3, 3, 1, 2),
        trace: &[0, 6],
    },
    // TLC applies the rest to A's step too, which it refuses, so x = 0 deadlocks
    Case {
        name: "CdotDeadlock",
        init: "x = 0",
        next: r"IF x = 0 THEN ((x' = 1 \/ x' = 1) \cdot (x' = x + 2)) /\ x' # 1 ELSE UNCHANGED x",
        checks: "INVARIANT Inv\n",
        exit: 11,
        totals: (1, 1, 0, 1),
        trace: &[0],
    },
    // x' # 1 reads x' before anything gives it a value: TLC's error, with nothing generated
    Case {
        name: "CdotEvalError",
        init: "x = 0",
        next: r"IF x = 0 THEN x' # 1 /\ ((x' = 1 \/ x' = 2) \cdot (x' = x + 2)) ELSE UNCHANGED x",
        checks: "INVARIANT Inv\n",
        exit: 75,
        totals: (1, 1, 0, 1),
        trace: &[0],
    },
    // the failure is two levels down, past the levels a compact or spilled search keeps
    Case {
        name: "StopChain",
        init: r"x \in {0, 1}",
        next: r"x < 9 /\ x' \in {x + 1, x + 2}",
        checks: "INVARIANT InvFour\n",
        exit: 12,
        totals: (8, 5, 1, 3),
        trace: &[0, 2, 4],
    },
];

fn spec(c: &Case, property: bool) -> (String, String) {
    let name = format!("{}{}", c.name, if property { "Live" } else { "" });
    let tla = format!(
        "---- MODULE {name} ----\nEXTENDS Integers\nVARIABLE x\nInit == {}\nNext == {}\nInv == x # 3 /\\ x # 5\nInvSix == x # 6\nInvFour == x # 4\nEv == <>(x > 100)\n====\n",
        c.init, c.next
    );
    (name, tla)
}

fn cfg(c: &Case, property: bool) -> String {
    format!(
        "INIT Init\nNEXT Next\n{}{}",
        c.checks,
        if property { "PROPERTY Ev\n" } else { "" }
    )
}

/// The x of each state of the report's trace
fn trace(v: &Value) -> Vec<Value> {
    v["trace"]
        .as_array()
        .unwrap_or_else(|| panic!("a trace: {v}"))
        .iter()
        .map(|s| s["vars"]["x"].clone())
        .collect()
}

/// TLC's totals, where `check --json` reports where the search stopped
fn stopped(v: &Value) -> (u64, u64, u64, u64) {
    let s = &v["runner"]["stopped_bfs"];
    let n = |k: &str| {
        s[k].as_u64()
            .unwrap_or_else(|| panic!("stopped_bfs.{k}: {v}"))
    };
    (n("generated"), n("distinct"), n("queue"), n("depth"))
}

/// TLC's totals for each case, on both CPU backends, in memory, in the compact set and
/// spilled, and with a liveness PROPERTY beside the invariants in memory and spilled
#[test]
fn a_stopped_search_reports_tlcs_totals_at_the_failure() {
    let dir = tempfile::tempdir().expect("temp dir");
    let spill = dir.path().join("spill");
    let spill = arg(&spill);
    let safety: &[&[&str]] = &[
        &[],
        &["--compact", "64"],
        &["--compact", "64", "--spill", spill, "--spill-ram", "0"],
    ];
    let liveness: &[&[&str]] = &[&[], &["--spill", spill, "--spill-ram", "0"]];
    for b in BACKENDS {
        for c in &CASES {
            for (property, modes) in [(false, safety), (true, liveness)] {
                let (name, tla) = spec(c, property);
                let (p, f) = write_spec(dir.path(), &name, &tla, &cfg(c, property));
                for extra in modes {
                    let mut args = vec![
                        "check",
                        arg(&p),
                        arg(&f),
                        "--cpu",
                        "--threads",
                        "1",
                        "--cpu-backend",
                        b,
                        "--json",
                    ];
                    args.extend(*extra);
                    let out = run(&args);
                    let v = json(&out);
                    let at = format!("{name} {b} {extra:?}: {v}");
                    assert_eq!(out.status.code(), Some(c.exit), "{at}");
                    assert_eq!(stopped(&v), c.totals, "{at}");
                    let want: Vec<Value> = c.trace.iter().map(|x| json!(x)).collect();
                    assert_eq!(trace(&v), want, "{at}");
                }
            }
        }
    }
}

/// `warpspec tlc` on `name` in `dir`, on `backend`
fn tlc(dir: &Path, name: &str, backend: &str) -> std::process::Output {
    Command::new(env!("CARGO_BIN_EXE_warpspec"))
        .args(["tlc", "-workers", "1", name])
        .env("WARPSPEC_GEN", generator())
        .env("WARPSPEC_CACHE_DIR", cache_dir())
        .env("WARPSPEC_CPU_BACKEND", backend)
        .env("WARPSPEC_NO_GPU", "1")
        .current_dir(dir)
        .output()
        .expect("run warpspec tlc")
}

/// `warpspec tlc` closes with TLC's totals and depth at the failure on both CPU backends
#[test]
fn tlc_closes_a_stopped_search_with_its_totals_at_the_failure() {
    let dir = tempfile::tempdir().expect("temp dir");
    for b in BACKENDS {
        for c in &CASES {
            let (name, tla) = spec(c, false);
            write_spec(dir.path(), &name, &tla, &cfg(c, false));
            let out = tlc(dir.path(), &name, b);
            let text = stdout(&out);
            let at = format!("{name} {b}: {text}");
            assert_eq!(out.status.code(), Some(c.exit), "{at}");
            let (generated, distinct, queue, depth) = c.totals;
            assert!(
                text.contains(&format!("{generated} states generated, {distinct} distinct states found, {queue} states left on queue.")),
                "{at}"
            );
            assert!(
                text.contains(&format!(
                    "The depth of the complete state graph search is {depth}."
                )),
                "{at}"
            );
        }
    }
}
