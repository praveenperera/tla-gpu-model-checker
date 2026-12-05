//! The CommunityModules operators TLC computes in Java, against TLC 1.8.0 with
//! CommunityModules (2026.12.04): what each family gives, the error each raises, and where
//! tier 0 refuses rather than answer unlike TLC. Processes run only under
//! [`EffectPolicy::Perform`], and only where TLC runs them once, at startup

use std::path::PathBuf;

use warpspec_interp::{EffectPolicy, Limits, Options, Report, Stop, Verdict, check};

fn spec(name: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join(format!("tests/specs/{name}.tla"))
}

fn run(name: &str, effects: EffectPolicy) -> Result<Report, Stop> {
    let opts = Options {
        effects,
        ..Options::default()
    };
    let cfg = spec(name).with_extension("cfg");
    check(&spec(name), &cfg, &opts, Limits::default())
}

/// The lines PrintT printed, each one value
fn printed(r: &Report) -> Vec<&str> {
    r.prints
        .iter()
        .map(|p| match p.as_slice() {
            [v] => v.as_str(),
            other => panic!("expected PrintT's one value, got {other:?}"),
        })
        .collect()
}

fn refusal(r: Result<Report, Stop>) -> String {
    match r {
        Err(Stop::Unsupported(m)) => m,
        other => panic!("expected a refusal, got {other:?}"),
    }
}

#[test]
fn pure_operators_print_as_tlc_prints_them() {
    let r = run("CommunityPure", EffectPolicy::Decline).expect("tier 0 checks it");
    assert_eq!(r.verdict, Verdict::Passed);
    assert_eq!((r.stats.distinct, r.stats.generated), (2, 3));
    // TLC's output, line for line
    assert_eq!(
        printed(&r),
        [
            r#"<<m1, "m1", TRUE, TRUE>>"#,
            r#"<<"zz", "aa", "mm">>"#,
            "{<<1, 2, 3>>, <<1, 3, 2>>, <<2, 1, 3>>, <<2, 3, 1>>, <<3, 1, 2>>, <<3, 2, 1>>}",
            r#"<<42, -7, "007">>"#,
            r#""[q |-> 1, b |-> {1, 2}, a |-> <<\"s\">>]""#,
            r#""{\"b\":[true],\"a\":[1,\"x\"]}""#,
            r#""[1,{\"k\":2}]""#,
            r#""{\"k\":1,\"j\":\"v\"}""#,
            r#"<<"{\"a\":1}", "[1,2]">>"#,
            "TRUE",
            r#""<g><rect x='1' fill='red' y='2' width='3' height='4'></rect><text x='0' y='0'>t<</text></g>""#,
            "[x |-> 10, y |-> 15]",
            "[x |-> 2, y |-> 5]",
            "<<162, 97, 97, 130, 1, 97, 101, 97, 98, 34>>",
            r#"[b |-> {m1}, a |-> <<1, "e">>]"#,
            r#""unset""#,
        ]
    );
}

#[test]
fn processes_in_assumes_run_once_each_as_tlc_runs_them() {
    let r = run("CommunityExec", EffectPolicy::Perform).expect("tier 0 checks it");
    assert_eq!(r.verdict, Verdict::Passed);
    assert_eq!((r.stats.distinct, r.stats.generated), (1, 2));
    assert_eq!(
        printed(&r),
        [
            "4",
            "TRUE",
            r#"[exitValue |-> 0, stdout |-> "hi\n", stderr |-> ""]"#,
            r#""v2\n""#,
            r#""err\n""#,
            r#""a-7\n""#,
            r#""\n""#,
        ]
    );
}

#[test]
fn a_speculative_check_refuses_the_first_process() {
    // the cold tier-0 check runs beside or before the compiled one, which runs it for real
    let m = refusal(run("CommunityExec", EffectPolicy::Decline));
    assert!(m.contains("IOUtils!IOExec"), "{m}");
    assert!(m.contains("speculative"), "{m}");
}

#[test]
fn a_process_for_each_state_is_refused() {
    let m = refusal(run("CommunityExecState", EffectPolicy::Perform));
    assert!(m.contains("IOUtils!IOExec"), "{m}");
    assert!(m.contains("for each state"), "{m}");
}

#[test]
fn a_record_tlc_prints_as_written_is_refused() {
    let m = refusal(run("CommunityRecordOrder", EffectPolicy::Decline));
    assert!(m.starts_with("ToString of a record"), "{m}");
    assert!(m.contains("[b |-> ..., a |-> ...]"), "{m}");
}

#[test]
fn a_record_written_in_tlcs_order_prints_as_tlc_prints_it() {
    let r = run("CommunityRecordInOrder", EffectPolicy::Decline).expect("tier 0 checks it");
    assert_eq!(r.verdict, Verdict::Passed);
    let ab = r#""[a |-> 2, b |-> 1]""#;
    let json = r#""{\"a\":2,\"b\":1}""#;
    let set = r#""{[a |-> 2, b |-> 1]}""#;
    assert_eq!(
        printed(&r),
        [
            r#"<<"a", "b">>"#,
            ab,
            ab,
            json,
            json,
            set,
            r#""<<[a |-> 2, b |-> 1]>>""#,
            r#""[a |-> 2, b |-> 3]""#,
            ab,
            set,
            ab,
            r#""[a |-> 1, b |-> 1]""#,
            // the invariant's, on the one state
            ab,
        ]
    );
}

#[test]
fn each_family_raises_the_error_tlc_raises() {
    // TLC stops on each with an evaluation error in the ASSUME (exit 10)
    let cases = [
        (1, r#"atoi of "x""#),
        (2, "ChiSquare"),
        (
            3,
            "FromCBOR: the initial byte 0xff is not well-formed at byte 0",
        ),
        (4, "TLCModelValue of a non-string 1"),
        (5, "IOExec of an empty command"),
        (6, "missing-community.json"),
        (7, "SVGElemToString"),
        (8, "Format specifier '%1$s'"),
    ];
    let dir = std::env::temp_dir().join(format!("warpspec-community-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("make a cfg directory");
    for (case, want) in cases {
        let cfg = dir.join(format!("CommunityErrors{case}.cfg"));
        std::fs::write(
            &cfg,
            format!("CONSTANT Case = {case}\nINIT Init\nNEXT Next\n"),
        )
        .expect("write the cfg");
        // under Perform too, as each fails before it would start a process or write
        let r = check(
            &spec("CommunityErrors"),
            &cfg,
            &Options {
                effects: EffectPolicy::Perform,
                ..Options::default()
            },
            Limits::default(),
        );
        match r {
            Ok(Report {
                verdict: Verdict::Assumption { message },
                ..
            }) => assert!(message.contains(want), "case {case}: {message}"),
            other => panic!("case {case}: expected TLC's error, got {other:?}"),
        }
    }
    assert!(!std::path::Path::new("never-written.csv").exists());
    std::fs::remove_dir_all(&dir).ok();
}
