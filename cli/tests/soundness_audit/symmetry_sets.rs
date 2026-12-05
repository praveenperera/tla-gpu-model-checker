//! A SYMMETRY set of fewer than two elements: TLC warns that it "contains less than two
//! elements" and checks every state, though its one member swaps A and B, where reducing by
//! that swap would merge x = A with x = B (TLC 2026.11.28)

use serde_json::json;

use crate::support::{Expect, Tlc, assert_every_run};

#[test]
fn a_symmetry_set_of_one_permutation_reduces_nothing() {
    // TLC: exit 12, Safe at x = B
    let swap = [json!({ "x": "A" }), json!({ "x": "B" })];
    assert_every_run(
        "SingleSwap",
        &[],
        &Expect::everywhere(Tlc::Violated("Safe", &swap)),
    );
    // TLC: 2 distinct states, 4 generated, depth 1
    assert_every_run(
        "SymmetricSingleton",
        &[],
        &Expect::everywhere(Tlc::Passed((2, 4, 1))),
    );
}
