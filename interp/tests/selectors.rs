//! Subexpression names (`D!2`, `D!lab(a)`, `Q!(1)`, `D!:!y`) evaluated as TLC evaluates them,
//! and the forms lowering does not resolve refused by name

use std::path::{Path, PathBuf};

use warpspec_interp::{Limits, Options, Stop, Verdict, check};

fn repo() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("interp/ sits in the repository root")
        .to_path_buf()
}

/// `specs/regress/Selectors.tla` asserts each selected value in its invariant; TLC passes it
/// with 3 distinct states, 4 generated, depth 3
#[test]
fn every_selector_form_reaches_tlc_verdict_and_counts() {
    let dir = repo().join("specs/regress");
    let r = check(
        &dir.join("Selectors.tla"),
        &dir.join("Selectors.cfg"),
        &Options::default(),
        Limits::default(),
    )
    .unwrap_or_else(|e| panic!("the interpreter declined Selectors: {e:?}"));
    assert!(matches!(r.verdict, Verdict::Passed), "{:?}", r.verdict);
    assert_eq!(
        (r.stats.distinct, r.stats.generated, r.stats.depth),
        (3, 4, 3)
    );
}

/// A selector into a `!`-name's own selection, or into a function definition, is refused
/// with the reason in the name the interpreter cannot find
#[test]
fn unresolved_selectors_are_refused_by_name() {
    let dir = tempfile::tempdir().expect("a temporary directory");
    let spec = dir.path().join("Refused.tla");
    let cfg = dir.path().join("Refused.cfg");
    let run = |inv: &str| {
        std::fs::write(
            &spec,
            format!(
                "---- MODULE Refused ----\nEXTENDS Naturals\nVARIABLE x\n\
                 IfE == IF x > 1 THEN 10 ELSE 20\nNest == IfE!1\n\
                 f[i \\in 1..3] == i + x\n\
                 Init == x = 0\nNext == x' = x\nInv == {inv}\n====\n"
            ),
        )
        .expect("the spec");
        std::fs::write(&cfg, "INIT Init\nNEXT Next\nINVARIANT Inv\n").expect("the cfg");
        match check(&spec, &cfg, &Options::default(), Limits::default()) {
            Err(Stop::Unsupported(why)) => why,
            other => panic!(
                "{inv}: expected a refusal, got {:?}",
                other.map(|r| r.verdict)
            ),
        }
    };
    assert_eq!(
        run("Nest!1 = x"),
        "the name Nest!1 (unsupported: it selects in a `!`-separated name), which no loaded definition defines"
    );
    assert_eq!(
        run("f!1 = 1..3"),
        "the name f!1 (unsupported: a subexpression of the function definition f), which no loaded definition defines"
    );
}
