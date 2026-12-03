//! Cranelift's `traced_successors` against the generated Rust model's `trace::successors` on
//! every reachable state: the same slots and successors, in the same order

use std::collections::{HashSet, VecDeque};

use warpspec_cranelift::TracedModel;

#[rustfmt::skip]
#[path = "../../model/gen/ewd998_n3.rs"]
mod ewd998_n3;
#[rustfmt::skip]
#[path = "../../model/gen/trace_missionaries.rs"]
mod trace_missionaries;
#[rustfmt::skip]
#[path = "../../model/gen/trace_hanoi.rs"]
mod trace_hanoi;

type Edges = Vec<(u32, Vec<u64>)>;

/// Walks the states `rust` reaches from `init` (up to `limit`), comparing each state's
/// traced successors under both builds; returns the states compared
fn compare(name: &str, init: &[Vec<u64>], limit: usize, rust: impl Fn(&[u64]) -> Edges) -> usize {
    let src = std::fs::read_to_string(format!(
        "{}/../model/gen/{name}.rs",
        env!("CARGO_MANIFEST_DIR")
    ))
    .expect("read the model");
    let m = warpspec_lir::lower(&src).unwrap_or_else(|e| panic!("{name}: {e}"));
    let traced = TracedModel::compile(&m).unwrap_or_else(|e| panic!("{name}: {e}"));
    let mut seen: HashSet<Vec<u64>> = init.iter().cloned().collect();
    let mut queue: VecDeque<Vec<u64>> = init.iter().cloned().collect();
    let mut compared = 0;
    while let Some(s) = queue.pop_front() {
        let want = rust(&s);
        let mut got = Edges::new();
        traced.traced_successors(&s, &mut |k, t| got.push((k, t.to_vec())));
        assert_eq!(got, want, "{name}: state {s:x?}");
        compared += 1;
        for (_, t) in want {
            if seen.len() < limit && seen.insert(t.clone()) {
                queue.push_back(t);
            }
        }
    }
    compared
}

macro_rules! rust_edges {
    ($m:ident) => {
        |s: &[u64]| -> Edges {
            let st: $m::State = s.try_into().expect("a state");
            let mut out = Edges::new();
            $m::trace::successors(&st, |k, t| out.push((k, t.to_vec())));
            out
        }
    };
}

#[test]
fn plain_slots_match_rustc() {
    let init: Vec<Vec<u64>> = ewd998_n3::INIT.iter().map(|s| s.to_vec()).collect();
    let n = compare("ewd998_n3", &init, 5000, rust_edges!(ewd998_n3));
    assert!(n >= 5000, "compared {n} states");
    let init: Vec<Vec<u64>> = trace_hanoi::INIT.iter().map(|s| s.to_vec()).collect();
    let n = compare("trace_hanoi", &init, 5000, rust_edges!(trace_hanoi));
    assert!(n > 10, "compared {n} states");
}

#[test]
fn cursor_slots_match_rustc() {
    let init: Vec<Vec<u64>> = trace_missionaries::INIT
        .iter()
        .map(|s| s.to_vec())
        .collect();
    let n = compare(
        "trace_missionaries",
        &init,
        5000,
        rust_edges!(trace_missionaries),
    );
    assert!(n > 10, "compared {n} states");
}
