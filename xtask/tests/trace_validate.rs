//! `verify validate-traces` against TLC: genuine counterexamples from the regression fixtures
//! pass, and each kind of corruption fails with a diagnosis naming the state or step. TLC
//! (`tla2tools.jar` and `java`) must be installed, as for every TLC-backed verify task

use std::path::{Path, PathBuf};
use std::time::Duration;

use serde_json::{Value, json};
use tempfile::TempDir;
use xtask::verify::trace_validate::oracle::Oracle;
use xtask::verify::trace_validate::{Expect, Row, RowVerdict, tools_dir, validate_report};

fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("xtask has a parent")
        .to_path_buf()
}

fn oracle() -> Oracle {
    let explicit = std::env::var_os("TRACE_VALIDATE_TOOLS").map(PathBuf::from);
    let tools = tools_dir(&root(), explicit).expect("tools dir");
    Oracle::in_tools(&tools, Duration::from_secs(120))
        .unwrap_or_else(|e| panic!("{e}; set TRACE_VALIDATE_TOOLS to the dir holding it"))
}

/// A counter that climbs to 5 and resets, with invariants and properties to violate
const COUNTER: &str = r"---- MODULE Counter ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Inc == x < 5 /\ x' = x + 1
Reset == x = 5 /\ x' = 0
Next == Inc \/ Reset
Low == x < 3
Below3 == x < 3
Tiny == x < 2
AlwaysLow == [](x < 3)
Fair == Init /\ [][Next]_x /\ WF_x(Next)
Unfair == Init /\ [][Next]_x
ReachesFive == <>(x = 5)
StaysLow == <>[](x < 5)
====
";

/// The Counter spec with `cfg`, in a scratch directory that also holds the TLC runs
struct Counter {
    dir: TempDir,
}

impl Counter {
    fn new(cfg: &str) -> Self {
        let dir = tempfile::tempdir().expect("tempdir");
        std::fs::write(dir.path().join("Counter.tla"), COUNTER).expect("write spec");
        std::fs::write(dir.path().join("Counter.cfg"), cfg).expect("write cfg");
        Self { dir }
    }

    fn check(&self, report: &Value) -> Row {
        let d = self.dir.path();
        validate_report(
            &oracle(),
            &d.join("Counter.tla"),
            &d.join("Counter.cfg"),
            report,
            Expect::Any,
            &d.join("work"),
        )
    }
}

/// A regression fixture's report, validated with TLC runs in a scratch directory
fn check_fixture(spec: &str, cfg: &str, report: &Value) -> Row {
    let work = tempfile::tempdir().expect("tempdir");
    let r = root().join("specs/regress");
    validate_report(
        &oracle(),
        &r.join(spec),
        &r.join(cfg),
        report,
        Expect::Any,
        work.path(),
    )
}

/// Trace steps from (action, tla map) pairs, numbered from 1
fn steps(states: &[(&str, Value)]) -> Vec<Value> {
    states
        .iter()
        .enumerate()
        .map(|(k, (action, tla))| json!({"action": action, "state": k + 1, "tla": tla}))
        .collect()
}

/// Counter states x = 0, 1, ... with `Inc` steps
fn counts(xs: &[i64]) -> Vec<(&'static str, Value)> {
    xs.iter()
        .enumerate()
        .map(|(k, x)| {
            let action = if k == 0 { "Initial predicate" } else { "Inc" };
            (action, json!({"x": x.to_string()}))
        })
        .collect()
}

fn invariant(name: &str, states: &[(&str, Value)]) -> Value {
    json!({"result": "violation", "violation": {"property": name}, "trace": steps(states)})
}

fn lasso(property: &str, stem: &[(&str, Value)], cycle: &[(&str, Value)], back: &str) -> Value {
    let all = steps(&[stem, cycle].concat());
    let (s, c) = all.split_at(stem.len());
    let back_to = if back == "Stuttering" {
        json!({"action": back, "state": stem.len() + 1})
    } else {
        json!({"action": back, "slot": 0, "state": stem.len() + 1})
    };
    json!({
        "result": "violation",
        "violation": {"kind": "temporal", "property": property},
        "lasso_trace": {"stem": s, "cycle": c, "back_to": back_to},
    })
}

fn assert_pass(row: &Row) {
    assert_eq!(row.verdict, RowVerdict::Pass, "{}", row.detail);
}

fn assert_fail(row: &Row, needle: &str) {
    assert_eq!(row.verdict, RowVerdict::Fail, "{}", row.detail);
    assert!(
        row.detail.contains(needle),
        "expected {needle:?} in {:?}",
        row.detail
    );
}

fn trace_rich() -> Vec<(&'static str, Value)> {
    let st =
        |hist: &str, info: &str, msgs: &str, pc: &str, queue: &str, seen: &str, trail: &str| {
            json!({
                "hist": hist, "info": info, "msgs": msgs, "pair": "<<0, \"x\">>", "pc": pc,
                "queue": queue, "seen": seen, "trail": trail,
            })
        };
    let empty = "(p1 :> {} @@ p2 :> {} @@ p3 :> {})";
    let info0 = "[count |-> 0, last |-> p1, ok |-> FALSE]";
    vec![
        (
            "Initial predicate",
            st(
                empty,
                info0,
                "{}",
                r#"(p1 :> "idle" @@ p2 :> "idle" @@ p3 :> "idle")"#,
                "<<>>",
                "<<FALSE, FALSE>>",
                "<<>>",
            ),
        ),
        (
            "Enqueue(p1)",
            st(
                empty,
                info0,
                "{}",
                r#"(p1 :> "wait" @@ p2 :> "idle" @@ p3 :> "idle")"#,
                "<<p1>>",
                "<<TRUE, FALSE>>",
                "<<>>",
            ),
        ),
        (
            "Enqueue(p2)",
            st(
                empty,
                info0,
                "{}",
                r#"(p1 :> "wait" @@ p2 :> "wait" @@ p3 :> "idle")"#,
                "<<p1, p2>>",
                "<<TRUE, FALSE>>",
                "<<>>",
            ),
        ),
        (
            "Enqueue(p3)",
            st(
                empty,
                info0,
                "{}",
                r#"(p1 :> "wait" @@ p2 :> "wait" @@ p3 :> "wait")"#,
                "<<p1, p2, p3>>",
                "<<TRUE, FALSE>>",
                "<<>>",
            ),
        ),
        (
            "Send(p1,0)",
            st(
                "(p1 :> {0, 7} @@ p2 :> {} @@ p3 :> {})",
                "[count |-> 1, last |-> p1, ok |-> TRUE]",
                "{[from |-> p1, val |-> 0]}",
                r#"(p1 :> "done" @@ p2 :> "wait" @@ p3 :> "wait")"#,
                "<<p1, p2, p3>>",
                "<<TRUE, TRUE>>",
                "<<[n |-> 0, who |-> p1]>>",
            ),
        ),
        (
            "Send(p2,0)",
            st(
                "(p1 :> {0, 7} @@ p2 :> {1, 7} @@ p3 :> {})",
                "[count |-> 2, last |-> p2, ok |-> TRUE]",
                "{[from |-> p1, val |-> 0], [from |-> p2, val |-> 1]}",
                r#"(p1 :> "done" @@ p2 :> "done" @@ p3 :> "wait")"#,
                "<<p1, p2, p3>>",
                "<<TRUE, FALSE>>",
                "<<[n |-> 0, who |-> p1], [n |-> 0, who |-> p2]>>",
            ),
        ),
    ]
}

#[test]
fn confirms_an_invariant_trace_with_model_values_and_named_actions() {
    let row = check_fixture(
        "TraceRich.tla",
        "TraceRich.cfg",
        &invariant("Safe", &trace_rich()),
    );
    assert_pass(&row);
    assert_eq!(row.counterexample, "invariant Safe");
    assert_eq!(row.states, "6");
    assert!(
        row.detail.contains("5/5 action names checked"),
        "{}",
        row.detail
    );
}

#[test]
fn refutes_a_step_under_the_wrong_action_name() {
    let mut trace = trace_rich();
    trace[1].0 = "Enqueue(p2)";
    let row = check_fixture("TraceRich.tla", "TraceRich.cfg", &invariant("Safe", &trace));
    assert_fail(&row, "step 1 -> 2 is not the action Enqueue(p2)");
}

#[test]
fn refutes_a_first_state_that_is_not_initial() {
    let c = Counter::new("INIT Init\nNEXT Next\nINVARIANT Low\n");
    assert_pass(&c.check(&invariant("Low", &counts(&[0, 1, 2, 3]))));
    assert_fail(
        &c.check(&invariant("Low", &counts(&[1, 2, 3]))),
        "state 1 is not an initial state",
    );
}

#[test]
fn refutes_a_jump_the_next_state_relation_does_not_allow() {
    let c = Counter::new("INIT Init\nNEXT Next\nINVARIANT Low\n");
    assert_fail(
        &c.check(&invariant("Low", &counts(&[0, 1, 3]))),
        "step 2 -> 3 (Inc) is not a step of the model",
    );
    assert_fail(
        &c.check(&invariant("Low", &counts(&[0, 1, 3]))),
        "x: 1 -> 3",
    );
}

#[test]
fn refutes_a_last_state_that_satisfies_the_invariant() {
    let c = Counter::new("INIT Init\nNEXT Next\nINVARIANT Low\n");
    assert_fail(
        &c.check(&invariant("Low", &counts(&[0, 1, 2]))),
        "state 3 satisfies Low",
    );
}

#[test]
fn refutes_a_trace_that_violates_an_invariant_before_its_end() {
    let c = Counter::new("INIT Init\nNEXT Next\nINVARIANT Tiny Low\n");
    assert_fail(
        &c.check(&invariant("Low", &counts(&[0, 1, 2, 3]))),
        "state 3 violates invariant Tiny before the end of the trace",
    );
}

#[test]
fn refutes_an_invariant_tlc_would_not_report_first() {
    let c = Counter::new("INIT Init\nNEXT Next\nINVARIANT Below3 Low\n");
    assert_fail(
        &c.check(&invariant("Low", &counts(&[0, 1, 2, 3]))),
        "an invariant listed before",
    );
}

#[test]
fn checks_a_box_property_tlc_reports_as_an_invariant() {
    let c = Counter::new("INIT Init\nNEXT Next\nPROPERTY AlwaysLow\n");
    assert_pass(&c.check(&invariant("AlwaysLow", &counts(&[0, 1, 2, 3]))));
    assert_fail(
        &c.check(&invariant("AlwaysLow", &counts(&[0, 1, 2]))),
        "state 3 satisfies AlwaysLow",
    );
    assert_fail(
        &c.check(&invariant("AlwaysLow", &counts(&[0, 1, 2, 3, 4]))),
        "TLC finds AlwaysLow violated by a behavior of 4 states, before state 5",
    );
}

#[test]
fn refutes_a_trace_that_revisits_a_state() {
    let c = Counter::new("INIT Init\nNEXT Next\nINVARIANT Low\n");
    assert_fail(
        &c.check(&invariant("Low", &counts(&[0, 1, 0, 1, 2, 3]))),
        "state 3 repeats state 1",
    );
}

#[test]
fn checks_a_deadlock_trace() {
    let st = |owner: &str, pc: &str| json!({"owner": owner, "pc": pc});
    let full = vec![
        (
            "Initial predicate",
            st("[a |-> None, b |-> None]", "(P :> 0 @@ Q :> 0)"),
        ),
        (
            "Acquire(P)",
            st("[a |-> P, b |-> None]", "(P :> 1 @@ Q :> 0)"),
        ),
        ("Acquire(Q)", st("[a |-> P, b |-> Q]", "(P :> 1 @@ Q :> 1)")),
    ];
    let deadlock = |s: &[(&str, Value)]| json!({"result": "deadlock", "trace": steps(s)});
    let row = check_fixture("TraceDeadlock.tla", "TraceDeadlock.cfg", &deadlock(&full));
    assert_pass(&row);
    assert_eq!(row.counterexample, "deadlock");
    assert_fail(
        &check_fixture(
            "TraceDeadlock.tla",
            "TraceDeadlock.cfg",
            &deadlock(&full[..2]),
        ),
        "state 2 is not a deadlock",
    );
}

#[test]
fn checks_an_invariant_evaluation_error() {
    let error = |xs: &[i64]| {
        let s: Vec<(&str, Value)> = xs
            .iter()
            .enumerate()
            .map(|(k, x)| {
                (
                    if k == 0 { "Initial predicate" } else { "Next" },
                    json!({"x": x.to_string()}),
                )
            })
            .collect();
        json!({
            "result": "error",
            "error": {"kind": "evaluation", "invariant": "InvNone"},
            "trace": steps(&s),
        })
    };
    assert_pass(&check_fixture(
        "ChooseNone.tla",
        "ChooseNoneInv.cfg",
        &error(&[0, 1]),
    ));
    assert_fail(
        &check_fixture("ChooseNone.tla", "ChooseNoneInv.cfg", &error(&[0])),
        "TLC evaluates InvNone in state 1 without error",
    );
}

#[test]
fn confirms_a_stuttering_lasso_of_an_unfair_spec() {
    let c = Counter::new("SPECIFICATION Unfair\nPROPERTY ReachesFive\n");
    let row = c.check(&lasso(
        "ReachesFive",
        &counts(&[0, 1]),
        &inc(&[2]),
        "Stuttering",
    ));
    assert_pass(&row);
    assert_eq!(row.counterexample, "lasso ReachesFive");
    assert_eq!(row.states, "2+1");
}

fn inc(xs: &[i64]) -> Vec<(&'static str, Value)> {
    xs.iter()
        .map(|x| ("Inc", json!({"x": x.to_string()})))
        .collect()
}

#[test]
fn refutes_a_lasso_that_does_not_start_in_an_initial_state() {
    let c = Counter::new("SPECIFICATION Unfair\nPROPERTY ReachesFive\n");
    assert_fail(
        &c.check(&lasso(
            "ReachesFive",
            &counts(&[1, 2]),
            &inc(&[3]),
            "Stuttering",
        )),
        "state 1 is not an initial state of Unfair",
    );
}

#[test]
fn refutes_a_lasso_with_an_illegal_stem_step() {
    let c = Counter::new("SPECIFICATION Unfair\nPROPERTY ReachesFive\n");
    assert_fail(
        &c.check(&lasso(
            "ReachesFive",
            &counts(&[0, 2]),
            &inc(&[3]),
            "Stuttering",
        )),
        "step 1 -> 2 is not a [Next]_vars step of Unfair",
    );
}

#[test]
fn checks_the_step_that_closes_the_cycle() {
    let c = Counter::new("SPECIFICATION Fair\nPROPERTY StaysLow\n");
    let full = counts(&[0, 1, 2, 3, 4, 5]);
    let row = c.check(&lasso("StaysLow", &[], &full, "Reset"));
    assert_pass(&row);
    assert!(
        row.detail.contains("6/6 action names checked"),
        "{}",
        row.detail
    );
    // 2 -> 0 is no step of the counter
    assert_fail(
        &c.check(&lasso("StaysLow", &[], &counts(&[0, 1, 2]), "Reset")),
        "the closing step 3 -> 1 is not a [Next]_vars step of Fair",
    );
    // 5 -> 0 is a Reset, not an Inc
    assert_fail(
        &c.check(&lasso("StaysLow", &[], &full, "Inc")),
        "the closing step 6 -> 1 is not the action Inc",
    );
}

#[test]
fn refutes_a_lasso_that_is_not_fair() {
    let c = Counter::new("SPECIFICATION Fair\nPROPERTY ReachesFive\n");
    assert_fail(
        &c.check(&lasso(
            "ReachesFive",
            &counts(&[0, 1]),
            &inc(&[2]),
            "Stuttering",
        )),
        "the lasso is not a fair behavior",
    );
}

#[test]
fn refutes_a_lasso_that_satisfies_the_property() {
    let c = Counter::new("SPECIFICATION Fair\nPROPERTY ReachesFive\n");
    assert_fail(
        &c.check(&lasso(
            "ReachesFive",
            &[],
            &counts(&[0, 1, 2, 3, 4, 5]),
            "Reset",
        )),
        "the lasso satisfies ReachesFive",
    );
}

#[test]
fn rejects_malformed_and_missing_counterexamples() {
    let c = Counter::new("SPECIFICATION Fair\nPROPERTY ReachesFive\n");
    let mut bad = lasso("ReachesFive", &[], &counts(&[0, 1, 2, 3, 4, 5]), "Reset");
    bad["lasso_trace"]["back_to"]["state"] = json!(3);
    assert_fail(&c.check(&bad), "malformed: `back_to` returns to state 3");

    let missing = json!({"result": "violation", "violation": {"property": "Low"}});
    let d = c.dir.path();
    let row = validate_report(
        &oracle(),
        &d.join("Counter.tla"),
        &d.join("Counter.cfg"),
        &missing,
        Expect::Safety,
        &d.join("work"),
    );
    assert_fail(&row, "warpspec printed none");
    let skipped = validate_report(
        &oracle(),
        &d.join("Counter.tla"),
        &d.join("Counter.cfg"),
        &json!({"result": "ok"}),
        Expect::Any,
        &d.join("work"),
    );
    assert_eq!(skipped.verdict, RowVerdict::Skip);
}
