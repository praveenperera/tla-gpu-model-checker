//! `warpspec sany` and `warpspec java` end to end: SANY's verdicts, exit codes and error
//! locations on the modules in `tests/specs/sany`, module lookup through the built-in
//! CommunityModules, `--lib`, `TLA_PATH` and `-DTLA-Library`, and `java` command lines
//! dispatched to `warpspec tlc` and `warpspec sany`
//!
//! The exit codes and locations are SANY's (tla2tools.jar, `tla2sany.SANY -error-codes`): 0
//! for an accepted spec, 4 for a semantic error and 255 for a spec that is missing or does not
//! parse

#[path = "support/harness.rs"]
mod harness;

use std::process::{Command, Output};

use serde_json::{Value, json};

use harness::{cache_dir, generator, json, repo, stdout};

const DIR: &str = "cli/tests/specs/sany";

fn warpspec(cmd: &str, args: &[&str]) -> Command {
    let mut c = Command::new(env!("CARGO_BIN_EXE_warpspec"));
    c.arg(cmd)
        .args(args)
        .env_remove("TLA_PATH")
        .current_dir(repo());
    c
}

fn sany(args: &[&str]) -> Output {
    warpspec("sany", args).output().expect("run warpspec sany")
}

fn stderr(o: &Output) -> String {
    String::from_utf8_lossy(&o.stderr).into_owned()
}

fn spec(name: &str) -> String {
    format!("{DIR}/{name}")
}

#[test]
fn accepted_specs_exit_zero_silently() {
    let lib = spec("lib");
    for args in [
        vec![spec("Valid.tla")],
        // SANY adds the extension a bare name lacks
        vec![spec("Valid")],
        // CommunityModules are built in
        vec![spec("Community.tla")],
        vec!["--lib".into(), lib.clone(), spec("UsesLib.tla")],
        vec![
            format!("--lib={lib}"),
            "-error-codes".into(),
            spec("UsesLib"),
        ],
        vec![spec("Valid.tla"), spec("Community.tla")],
    ] {
        let args: Vec<&str> = args.iter().map(String::as_str).collect();
        let out = sany(&args);
        assert_eq!(out.status.code(), Some(0), "{args:?}: {}", stderr(&out));
        assert_eq!((stdout(&out), stderr(&out)), (String::new(), String::new()));
    }

    let out = warpspec("sany", &[&spec("UsesLib.tla")])
        .env("TLA_PATH", spec("lib"))
        .output()
        .expect("run warpspec sany");
    assert_eq!(out.status.code(), Some(0), "{}", stderr(&out));
}

#[test]
fn errors_exit_with_sanys_codes_at_their_locations() {
    let cases: &[(&[&str], i32, &str)] = &[
        (
            &["cli/tests/specs/sany/ParseError.tla"],
            255,
            "cli/tests/specs/sany/ParseError.tla:6:1: parse error in module ParseError: was expecting an expression, encountered \"====\"\n",
        ),
        (
            &["-error-codes", "cli/tests/specs/sany/SemanticError"],
            4,
            "cli/tests/specs/sany/SemanticError.tla:5:14: semantic error in module SemanticError: Unknown operator: `y'.\n",
        ),
        // a module in a --lib directory that fails to parse is reported in its own file
        (
            &[
                "--lib",
                "cli/tests/specs/sany/lib",
                "cli/tests/specs/sany/UsesBroken.tla",
            ],
            255,
            "cli/tests/specs/sany/lib/Broken.tla:4:1: parse error in module Broken: was expecting an expression, encountered \"====\"\n",
        ),
        (
            &["cli/tests/specs/sany/UsesLib.tla"],
            255,
            "cli/tests/specs/sany/UsesLib.tla: load error in module UsesLib: cannot find source file for module Helper imported in module UsesLib\n",
        ),
        (
            &["cli/tests/specs/sany/Missing"],
            255,
            "cli/tests/specs/sany/Missing.tla: load error in module Missing: cannot read cli/tests/specs/sany/Missing.tla\n",
        ),
        // every spec is checked, and the worst sets the exit code
        (
            &[
                "cli/tests/specs/sany/SemanticError.tla",
                "cli/tests/specs/sany/Valid.tla",
                "cli/tests/specs/sany/ParseError.tla",
            ],
            255,
            "cli/tests/specs/sany/SemanticError.tla:5:14: semantic error in module SemanticError: Unknown operator: `y'.\ncli/tests/specs/sany/ParseError.tla:6:1: parse error in module ParseError: was expecting an expression, encountered \"====\"\n",
        ),
    ];
    for (args, code, err) in cases {
        let out = sany(args);
        assert_eq!(out.status.code(), Some(*code), "{args:?}: {}", stderr(&out));
        assert_eq!(stderr(&out), *err, "{args:?}");
        assert_eq!(stdout(&out), "", "{args:?}");
    }
}

#[test]
fn json_reports_every_spec() {
    let out = sany(&["--json", &spec("SemanticError.tla"), &spec("Valid.tla")]);
    assert_eq!(out.status.code(), Some(4));
    assert_eq!(stderr(&out), "");
    assert_eq!(
        json(&out),
        json!({
            "accepted": false,
            "exit_code": 4,
            "specs": [
                {
                    "spec": "cli/tests/specs/sany/SemanticError.tla",
                    "module": "SemanticError",
                    "accepted": false,
                    "errors": [{
                        "phase": "semantic",
                        "module": "SemanticError",
                        "file": "cli/tests/specs/sany/SemanticError.tla",
                        "range": {"begin_line": 5, "begin_col": 14, "end_line": 5, "end_col": 14},
                        "message": "Unknown operator: `y'.",
                    }],
                    "warnings": [],
                },
                {
                    "spec": "cli/tests/specs/sany/Valid.tla",
                    "module": "Valid",
                    "accepted": true,
                    "errors": [],
                    "warnings": [],
                },
            ],
        })
    );

    let out = sany(&["--json", &spec("ParseError.tla")]);
    assert_eq!(out.status.code(), Some(255));
    let v = json(&out);
    assert_eq!(v["exit_code"], 255);
    assert_eq!(
        v["specs"][0]["errors"][0]["range"],
        json!({"begin_line": 6, "begin_col": 1, "end_line": 6, "end_col": 4})
    );

    // a bad command line still gives one JSON object
    let out = sany(&["--json", "-S", &spec("Valid.tla")]);
    assert_eq!(out.status.code(), Some(1));
    let v = json(&out);
    assert_eq!(v["accepted"], false);
    assert_eq!(v["specs"], Value::Array(Vec::new()));
    assert!(v["error"].as_str().is_some_and(|e| e.contains("-S")), "{v}");
}

#[test]
fn java_runs_sany() {
    let java = |args: &[&str]| warpspec("java", args).output().expect("run warpspec java");
    let out = java(&[
        "-XX:+UseParallelGC",
        "-cp",
        "/nonexistent/tla2tools.jar",
        "tla2sany.SANY",
        &spec("Valid.tla"),
    ]);
    assert_eq!(out.status.code(), Some(0), "{}", stderr(&out));

    // the same exit code and stderr as warpspec sany
    for spec in [spec("SemanticError.tla"), spec("ParseError.tla")] {
        let shim = java(&[
            "-cp",
            "tla2tools.jar",
            "tla2sany.SANY",
            "-error-codes",
            &spec,
        ]);
        let direct = sany(&["-error-codes", &spec]);
        assert_ne!(direct.status.code(), Some(0));
        assert_eq!(shim.status.code(), direct.status.code(), "{spec}");
        assert_eq!(stderr(&shim), stderr(&direct), "{spec}");
    }

    // -DTLA-Library is the search path, as --lib is
    let lib = format!("-DTLA-Library={}", spec("lib"));
    let out = java(&["-cp", "t.jar", &lib, "tla2sany.SANY", &spec("UsesLib.tla")]);
    assert_eq!(out.status.code(), Some(0), "{}", stderr(&out));
    let out = java(&["-cp", "t.jar", "tla2sany.SANY", &spec("UsesLib.tla")]);
    assert_eq!(out.status.code(), Some(255), "{}", stderr(&out));
}

#[test]
fn java_refuses_other_main_classes() {
    for (args, says) in [
        (&["-cp", "t.jar", "tlc2.REPL"][..], "not tlc2.REPL"),
        (
            &["-cp", "t.jar", "pcal.trans", "S.tla"],
            "PlusCal translator",
        ),
        (&["-cp", "t.jar"], "missing the main class"),
        (&["-jar", "other.jar", "S"], "cannot tell the main class"),
        (
            &["-bogus", "tlc2.TLC", "S"],
            "unrecognized java option: -bogus",
        ),
    ] {
        let out = warpspec("java", args).output().expect("run warpspec java");
        assert_eq!(out.status.code(), Some(1), "{args:?}");
        assert!(stderr(&out).contains(says), "{args:?}: {}", stderr(&out));
        assert_eq!(stdout(&out), "", "{args:?}");
    }
}

/// `warpspec CMD ARGS` checking on the CPU, sharing the tests' generator and cache
fn checking(cmd: &str, args: &[&str]) -> Output {
    warpspec(cmd, args)
        .env("WARPSPEC_GEN", generator())
        .env("WARPSPEC_CACHE_DIR", cache_dir())
        .env("WARPSPEC_NO_GPU", "1")
        .output()
        .expect("run warpspec")
}

/// TLC's output without the line that times the run
fn untimed(o: &Output) -> String {
    stdout(o)
        .lines()
        .filter(|l| !l.starts_with("Finished in "))
        .map(|l| format!("{l}\n"))
        .collect()
}

#[test]
fn java_runs_tlc() {
    let jvm = ["-XX:+UseParallelGC", "-cp", "/nonexistent/tla2tools.jar"];
    for tlc_args in [
        &[
            "-config",
            "CounterInvariant.cfg",
            "cli/tests/specs/tlc/Counter",
        ][..],
        &["cli/tests/specs/tlc/ParseError"],
        &["-workers", "1", "cli/tests/specs/tlc/Counter.tla"],
    ] {
        let shim = checking("java", &[&jvm[..], &["tlc2.TLC"], tlc_args].concat());
        let direct = checking("tlc", tlc_args);
        assert_eq!(
            shim.status.code(),
            direct.status.code(),
            "{tlc_args:?}: {}",
            stderr(&shim)
        );
        assert_eq!(untimed(&shim), untimed(&direct), "{tlc_args:?}");
    }

    // -DTLA-Library reaches the check as --lib does
    let lib = format!("-DTLA-Library={}", spec("lib"));
    let out = checking(
        "java",
        &[&jvm[..], &[&lib, "tlc2.TLC", &spec("UsesLib")]].concat(),
    );
    assert_eq!(
        out.status.code(),
        Some(0),
        "{}{}",
        stdout(&out),
        stderr(&out)
    );
    assert!(
        stdout(&out).contains("3 distinct states found"),
        "{}",
        stdout(&out)
    );
    let out = checking(
        "java",
        &[&jvm[..], &["tlc2.TLC", &spec("UsesLib")]].concat(),
    );
    assert_eq!(out.status.code(), Some(150), "{}", stdout(&out));
    assert!(
        stdout(&out).contains("cannot find source file for module Helper"),
        "{}",
        stdout(&out)
    );
}
