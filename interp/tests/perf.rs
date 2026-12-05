//! The interpreter's fast paths against TLC: each spec here takes a shortcut the search makes
//! for speed (a part with no model value skipped by SYMMETRY, a successor probed before it is
//! built, a CONSTRAINT decided before every variable is assigned), and must give what TLC
//! 2026.12.01 gives for it, counts, verdict and trace

use std::path::PathBuf;

use warpspec_interp::{Limits, Options, Report, Stop, Verdict, check};

fn path(name: &str, ext: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join(format!("tests/specs/{name}.{ext}"))
}

fn run(name: &str) -> Result<Report, Stop> {
    check(
        &path(name, "tla"),
        &path(name, "cfg"),
        &Options::default(),
        Limits::default(),
    )
}

/// The distinct and generated states of a passing check
fn passed(name: &str) -> (u64, u64) {
    match run(name) {
        Ok(r) if r.verdict == Verdict::Passed => (r.stats.distinct, r.stats.generated),
        other => panic!("{name}: expected a pass, got {other:?}"),
    }
}

#[test]
fn symmetry_permutes_model_values_nested_beside_model_free_parts() {
    // model values in a record field, a function's keys, a sequence of records holding sets,
    // and a set of tuples, beside integer, string and set parts holding none
    assert_eq!(passed("SymNested"), (54, 90));
}
