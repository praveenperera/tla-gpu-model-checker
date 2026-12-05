//! A plain, `--compact` or `--spill` search that stopped mid-level printed the totals it held
//! as the failing level started, where TLC prints its own wherever its one worker stopped, and
//! its trace ended in the first kept successor that failed even when a pruned one Next built
//! before it failed first. The labeled search now places the plain search's stop again, with
//! no effects, and gives TLC's totals there, and the trace takes the first failing successor in
//! Next's order. When TLC meets another failure first, the totals are unknown, and `warpspec
//! tlc` stops rather than print counts TLC would not

use serde_json::{Value, json};

use crate::harness::{json, run};
use crate::support::{BACKENDS, arg, tlc, write_spec};

/// TLC (2026.12.05): C prunes x = 1, which Next builds before x = 2 and which still fails
/// Inv, so the trace ends in it, exit 12, 2 / 1 / 0 at depth 1
const PRUNED_FIRST: &str = "---- MODULE PrunedFirst ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = 1 \\/ x' = 2
C == x # 1
Inv == x = 0
====
";

/// TLC (2026.12.05): x = 4, the third successor of x = 1, breaks Inv while x = 2 and x = 3
/// still wait their turn, exit 12, 7 / 5 / 2 at depth 3
const MID_LEVEL: &str = "---- MODULE MidLevel ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == \\E i \\in 1..3 : x' = x + i
Inv == x # 4
====
";

/// TLC (2026.12.05): Check raises an Assert on x = 4, which Next built from x = 1, so TLC
/// counts it and its trace ends there, exit 14, 7 / 4 / 2 at depth 2
const CONSTRAINT_FAULT: &str = "---- MODULE ConstraintFault ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == \\E i \\in 1..3 : x' = x + i
Check == IF x = 4 THEN Assert(FALSE, \"constraint failed\") ELSE x < 6
====
";

/// TLC (2026.12.05): A raises an Assert on the step to x = 1, the only successor, exit 14,
/// 2 / 1 / 0 at depth 1
const ACTION_FAULT: &str = "---- MODULE ActionFault ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x' = 1
A == IF x' = 1 THEN Assert(FALSE, \"action constraint failed\") ELSE TRUE
====
";

/// TLC (2026.12.05): as `MID_LEVEL`, with Next printing each state it expands, so it prints
/// 0 and 1 once each before 7 / 5 / 2
const MID_LEVEL_PRINT: &str = "---- MODULE MidLevelPrint ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == PrintT(<<\"EXPAND\", x>>) /\\ \\E i \\in 1..3 : x' = x + i
Inv == x # 4
====
";

/// TLC (2026.12.05): as `MID_LEVEL`, with Next writing a register, exit 12 with 7 / 5 / 2;
/// the search placing the stop replays the registers from the start
const MID_LEVEL_SET: &str = "---- MODULE MidLevelSet ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == TLCSet(1, x) /\\ \\E i \\in 1..3 : x' = x + i
Inv == x # 4
====
";

/// TLC (2026.12.05) with `INVARIANTS A B`: x = 1 comes first among x = 0's successors, so B
/// fails first, exit 12, 2 / 2 / 0 at depth 2. Every search warpspec runs ranks the level's
/// failures and reports A at x = 2, so it knows no totals of TLC's for that verdict
const OTHER_FIRST: &str = "---- MODULE OtherFirst ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == (x' = 1) \\/ (x' = 2)
A == x # 2
B == x # 1
====
";

/// The storage modes each plain case runs under, as the check's further options
fn modes(spill: &str) -> [(&'static str, Vec<&str>); 3] {
    [
        ("exact", vec![]),
        ("compact", vec!["--compact", "64"]),
        (
            "spill",
            vec!["--compact", "64", "--spill", spill, "--spill-ram", "0"],
        ),
    ]
}

/// The exit code and report of checking `tla` with `cfg` on `backend`, one thread, plus `more`
fn check(
    dir: &std::path::Path,
    name: &str,
    (tla, cfg): (&str, &str),
    backend: &str,
    more: &[&str],
) -> (Option<i32>, Value) {
    let (spec, conf) = write_spec(dir, name, tla, cfg);
    let mut args = vec![
        "check",
        arg(&spec),
        arg(&conf),
        "--cpu",
        "--cpu-backend",
        backend,
        "--threads",
        "1",
        "--json",
    ];
    args.extend_from_slice(more);
    let out = run(&args);
    (out.status.code(), json(&out))
}

/// The search's totals where it stopped, as TLC prints them
fn stopped(v: &Value) -> Value {
    let s = &v["runner"]["stopped_bfs"];
    json!([s["generated"], s["distinct"], s["queue"], s["depth"]])
}

/// The trace's states, as the values of `x`, each with whether a CONSTRAINT pruned it
fn trace(v: &Value) -> Vec<(Value, bool)> {
    v["trace"]
        .as_array()
        .map(|t| {
            t.iter()
                .map(|s| (s["vars"]["x"].clone(), s["pruned"] == true))
                .collect()
        })
        .unwrap_or_default()
}

#[test]
fn a_plain_search_stops_with_tlc_s_totals_and_trace() {
    let dir = tempfile::tempdir().expect("temp dir");
    let d = dir.path();
    let cases = [
        (
            "PrunedFirst",
            PRUNED_FIRST,
            "INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTRAINT C\n",
            12,
            json!([2, 1, 0, 1]),
            vec![(json!(0), false), (json!(1), true)],
        ),
        (
            "MidLevel",
            MID_LEVEL,
            "INIT Init\nNEXT Next\nINVARIANT Inv\n",
            12,
            json!([7, 5, 2, 3]),
            vec![(json!(0), false), (json!(1), false), (json!(4), false)],
        ),
        (
            "ConstraintFault",
            CONSTRAINT_FAULT,
            "INIT Init\nNEXT Next\nCONSTRAINT Check\n",
            14,
            json!([7, 4, 2, 2]),
            vec![(json!(0), false), (json!(1), false), (json!(4), true)],
        ),
        (
            "ActionFault",
            ACTION_FAULT,
            "INIT Init\nNEXT Next\nACTION_CONSTRAINT A\n",
            14,
            json!([2, 1, 0, 1]),
            vec![(json!(0), false), (json!(1), true)],
        ),
    ];
    for (name, tla, cfg, code, totals, states) in cases {
        for b in BACKENDS {
            let spill = d.join(format!("spill-{name}-{b}"));
            for (mode, more) in modes(arg(&spill)) {
                let _ = std::fs::remove_dir_all(&spill);
                let at = format!("{name} {b} {mode}");
                let (got, v) = check(d, name, (tla, cfg), b, &more);
                assert_eq!(got, Some(code), "{at}: {v}");
                assert_eq!(stopped(&v), totals, "{at}: {v}");
                assert_eq!(v["runner"]["stopped_bfs_unknown"], Value::Null, "{at}: {v}");
                assert_eq!(trace(&v), states, "{at}: {v}");
            }
        }
    }
}

/// The search run again to place the stop prints nothing, so Next's prints appear once each,
/// as TLC's do, and TLC's closing totals follow
#[test]
fn placing_the_stop_again_repeats_no_print() {
    let dir = tempfile::tempdir().expect("temp dir");
    let d = dir.path();
    write_spec(
        d,
        "MidLevelPrint",
        MID_LEVEL_PRINT,
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
    );
    for b in BACKENDS {
        let (code, text) = tlc(d, b, &["MidLevelPrint"]);
        assert_eq!(code, Some(12), "{b}: {text}");
        let search = text
            .split("Error: The behavior up to this point is:")
            .next()
            .unwrap_or_default();
        let expands: Vec<&str> = search
            .lines()
            .filter(|l| l.starts_with("<<\"EXPAND\""))
            .collect();
        assert_eq!(
            expands,
            ["<<\"EXPAND\", 0>>", "<<\"EXPAND\", 1>>"],
            "{b}: {text}"
        );
        assert!(
            text.contains("7 states generated, 5 distinct states found, 2 states left on queue.")
                && text.contains("The depth of the complete state graph search is 3."),
            "{b}: {text}"
        );
    }
}

/// A model that writes TLC's registers is searched again from the registers' start, so its
/// stop gets TLC's totals too
#[test]
fn a_register_writer_s_stop_is_placed() {
    let dir = tempfile::tempdir().expect("temp dir");
    let d = dir.path();
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    for b in BACKENDS {
        let (code, v) = check(d, "MidLevelSet", (MID_LEVEL_SET, cfg), b, &[]);
        assert_eq!(code, Some(12), "{b}: {v}");
        assert_eq!(stopped(&v), json!([7, 5, 2, 3]), "{b}: {v}");
        assert_eq!(
            trace(&v),
            [(json!(0), false), (json!(1), false), (json!(4), false)],
            "{b}: {v}"
        );

        let (code, text) = tlc(d, b, &["MidLevelSet"]);
        assert_eq!(code, Some(12), "{b}: {text}");
        assert!(
            text.contains("7 states generated, 5 distinct states found, 2 states left on queue."),
            "{b}: {text}"
        );
    }
}

/// Where TLC meets another failure first, `warpspec check` keeps its ranked verdict and trace
/// with the totals unknown, and `warpspec tlc` stops (exit 1) rather than print the level's
/// starting counts as TLC's
#[test]
fn a_stop_tlc_does_not_make_has_no_totals() {
    let dir = tempfile::tempdir().expect("temp dir");
    let d = dir.path();
    let cfg = "INIT Init\nNEXT Next\nINVARIANTS A B\n";
    for b in BACKENDS {
        let spill = d.join(format!("spill-other-{b}"));
        for (mode, more) in modes(arg(&spill)) {
            let _ = std::fs::remove_dir_all(&spill);
            let at = format!("{b} {mode}");
            let (code, v) = check(d, "OtherFirst", (OTHER_FIRST, cfg), b, &more);
            assert_eq!(code, Some(12), "{at}: {v}");
            assert_eq!(v["violation"]["property"], "A", "{at}: {v}");
            assert_eq!(v["runner"]["stopped_bfs"], Value::Null, "{at}: {v}");
            assert!(
                v["runner"]["stopped_bfs_unknown"]
                    .as_str()
                    .is_some_and(|w| w.contains("TLC meets another failure first")),
                "{at}: {v}"
            );
            assert_eq!(
                trace(&v),
                [(json!(0), false), (json!(2), false)],
                "{at}: {v}"
            );
        }

        let (code, text) = tlc(d, b, &["OtherFirst"]);
        assert_eq!(code, Some(1), "{b}: {text}");
        assert!(
            text.contains("Invariant A is violated, but warpspec cannot give TLC's totals")
                && !text.contains("states generated,")
                && !text.contains("The behavior up to this point is"),
            "{b}: {text}"
        );
    }
}
