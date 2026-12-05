//! When and at which level TLC evaluates a check: the CONSTRAINT runs on every state Init
//! gives, a repeat too, before the repeat is dropped, so its `TLCSet` runs each time; and a
//! step's `[][A]_v` PROPERTY and ACTION_CONSTRAINT read `TLCGet("level")` as the level of the
//! state the step leaves, where an invariant and a CONSTRAINT read the new state's
//! (TLC 2026.11.28)

use serde_json::json;

use crate::support::{Expect, Tlc, assert_every_run};

#[test]
fn the_constraint_runs_on_a_repeated_initial_state() {
    // TLC: exit 12, 3 generated, 2 distinct, Safe at x = 1
    let step = [json!({ "x": 0 }), json!({ "x": 1 })];
    let want = Expect {
        // the compiled model checks a CONSTRAINT that sets a register only on exact storage
        compact: Tlc::Stopped("runner"),
        ..Expect::everywhere(Tlc::Violated("Safe", &step))
    };
    assert_every_run("DupInitSwallow", &[], &want);
}

#[test]
fn a_step_reads_the_level_of_the_state_it_leaves() {
    // `[][x' = TLCGet("level")]_x` fails on 0 -> 2, taken at level 1 (TLC: exit 13), which
    // the generator refuses
    let jump = [json!({ "x": 0 }), json!({ "x": 2 })];
    let want = Expect {
        tier0: Tlc::ActionViolated("Safe", &jump),
        ..Expect::everywhere(Tlc::Refused)
    };
    assert_every_run("ActionLevelMiss", &[], &want);
    // `ACTION_CONSTRAINT TLCGet("level") = 1` keeps 0 -> 1, and x = 2, which it prunes,
    // still fails its invariant (TLC: exit 12)
    let climb = [json!({ "x": 0 }), json!({ "x": 1 }), json!({ "x": 2 })];
    let want = Expect::everywhere(Tlc::Violated("Safe", &climb));
    assert_every_run("ActionConstraintLevel", &[], &want);
}
