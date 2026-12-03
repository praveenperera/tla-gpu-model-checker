//! A model written in C against the model ABI (tests/fixtures/diehard.c), compiled into a
//! shared library and run by `gen-cpu-bfs --lib`: counts, verdicts and the counterexample
//! trace must match TLC's. Only a runner built with the `dynamic` feature loads one
#![cfg(feature = "dynamic")]

use std::path::{Path, PathBuf};
use std::process::Command;

use serde_json::Value;

fn fixtures() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures")
}

/// `diehard.c` built into a shared library with `$CC` (else `cc`) and `defines`
fn build(name: &str, defines: &[&str]) -> PathBuf {
    let out = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("model_abi").join(format!("{name}.{}", std::env::consts::DLL_EXTENSION));
    std::fs::create_dir_all(out.parent().unwrap()).unwrap();
    let cc = std::env::var("CC").unwrap_or_else(|_| "cc".into());
    let mut cmd = Command::new(&cc);
    cmd.args(["-std=c99", "-O2", "-shared", "-fPIC", "-I"]).arg(fixtures()).args(defines).arg(fixtures().join("diehard.c")).arg("-o").arg(&out);
    let res = cmd.output().unwrap_or_else(|e| panic!("run {cc}: {e}"));
    assert!(res.status.success(), "{cc} failed: {}", String::from_utf8_lossy(&res.stderr));
    out
}

fn host(args: &[&str]) -> (bool, Value, String) {
    host_in(Path::new("."), args)
}

/// `tla-gpu-host` with `args`, run in `dir`
fn host_in(dir: &Path, args: &[&str]) -> (bool, Value, String) {
    let out = Command::new(env!("CARGO_BIN_EXE_tla-gpu-host")).args(args).current_dir(dir).output().expect("run tla-gpu-host");
    let stdout = String::from_utf8_lossy(&out.stdout);
    let json = stdout.lines().last().and_then(|l| serde_json::from_str(l).ok()).unwrap_or(Value::Null);
    (out.status.success(), json, String::from_utf8_lossy(&out.stderr).into_owned())
}

fn counts(v: &Value) -> (u64, u64, u64) {
    (v["distinct"].as_u64().unwrap(), v["generated_all"].as_u64().unwrap(), v["depth"].as_u64().unwrap())
}

#[test]
fn c_model_matches_tlc_counts() {
    let lib = build("diehard", &[]);
    let lib = lib.to_str().unwrap();
    // TLC 1.8.0 on DieHard.tla with INVARIANT TypeOK: 97 states generated, 16 distinct, depth 8
    let (ok, v, stderr) = host(&["gen-cpu-bfs", "--lib", lib, "--threads", "4"]);
    assert!(ok, "{stderr}");
    assert_eq!(counts(&v), (16, 97, 8));
    assert_eq!(v["spec"], "DieHard");
    assert_eq!(v["state_bytes"], 8);

    let (ok, v, stderr) = host(&["gen-cpu-bfs", "--lib", lib, "--threads", "2", "--compact", "1024", "--slots", "4096"]);
    assert!(ok, "{stderr}");
    assert_eq!(counts(&v), (16, 97, 8));
}

/// A bare file name is the library in the working directory, not one the loader's search
/// path finds
#[test]
fn bare_library_name_is_the_working_directorys() {
    let lib = build("diehard_bare", &[]);
    let name = lib.file_name().unwrap().to_str().unwrap();
    let (ok, v, stderr) = host_in(lib.parent().unwrap(), &["gen-cpu-bfs", "--lib", name, "--threads", "2"]);
    assert!(ok, "{stderr}");
    assert_eq!(counts(&v), (16, 97, 8));
}

#[test]
fn c_model_violation_has_tlcs_trace() {
    let lib = build("diehard_notsolved", &["-DWS_NOT_SOLVED"]);
    let (ok, v, stderr) = host(&["gen-cpu-bfs", "--lib", lib.to_str().unwrap(), "--threads", "4"]);
    assert!(!ok);
    // results/tlc/examples/diehard_diehard-w1.log, without TLC's source locations
    let tlc = "Error: Invariant NotSolved is violated.\nError: The behavior up to this point is:\n\
State 1: <Initial predicate>\n/\\ big = 0\n/\\ small = 0\n\n\
State 2: <FillBigJug>\n/\\ big = 5\n/\\ small = 0\n\n\
State 3: <BigToSmall>\n/\\ big = 2\n/\\ small = 3\n\n\
State 4: <EmptySmallJug>\n/\\ big = 2\n/\\ small = 0\n\n\
State 5: <BigToSmall>\n/\\ big = 0\n/\\ small = 2\n\n\
State 6: <FillBigJug>\n/\\ big = 5\n/\\ small = 2\n\n\
State 7: <BigToSmall>\n/\\ big = 4\n/\\ small = 3\n\n";
    assert!(stderr.starts_with(tlc), "{stderr}");
    assert_eq!(v["violation"], serde_json::json!({"kind": "invariant", "name": "NotSolved"}));
    assert_eq!(v["trace"][6]["vars"], serde_json::json!({"big": 4, "small": 3}));
}

/// `--continue` and `--dfid` run a model library through their own drivers: the full space
/// with TLC's trace to the violation, and the iterative deepening the compiled-in DieHard gives
#[test]
fn c_model_runs_under_continue_and_dfid() {
    let lib = build("diehard_drivers", &["-DWS_NOT_SOLVED"]);
    let lib = lib.to_str().unwrap();
    let (_, v, stderr) = host(&["gen-cpu-bfs", "--lib", lib, "--continue", "--threads", "2"]);
    assert_eq!(counts(&v), (16, 97, 8), "{stderr}");
    assert_eq!(v["violations"][0]["name"], "NotSolved");
    assert_eq!(v["violations"][0]["depth"], 7);

    // the compiled-in DieHard checks NotSolved too, so both stop on the same violation
    let (ok, v, _) = host(&["gen-cpu-dfid", "--lib", lib, "--max-depth", "9"]);
    let (want_ok, want, _) = host(&["gen-cpu-dfid", "--model", "trace_diehard", "--max-depth", "9"]);
    assert!(!ok && !want_ok);
    assert_eq!(v["violation"], serde_json::json!({"kind": "invariant", "name": "NotSolved"}));
    assert_eq!(v["violation"], want["violation"]);
    assert_eq!(v["trace"], want["trace"]);

    // without NotSolved, a depth past the diameter reaches all 16 states
    let plain = build("diehard", &[]);
    let (ok, v, stderr) = host(&["gen-cpu-dfid", "--lib", plain.to_str().unwrap(), "--max-depth", "9"]);
    assert!(ok, "{stderr}");
    assert_eq!((counts(&v).0, counts(&v).2), (16, 8));
    assert_eq!(v["dfid"]["complete"], true);
}

#[test]
fn model_libraries_are_cpu_only_and_checked() {
    let lib = build("diehard_gpu", &[]);
    let (ok, _, stderr) = host(&["gen-gpu-bfs", "--lib", lib.to_str().unwrap()]);
    assert!(!ok);
    assert!(stderr.contains("runs only models compiled into the runner") || stderr.contains("built without the gpu feature"), "{stderr}");

    let (ok, _, stderr) = host(&["gen-cpu-bfs", "--lib", fixtures().join("diehard.c").to_str().unwrap()]);
    assert!(!ok);
    assert!(stderr.contains("load model library"), "{stderr}");

    let (ok, _, stderr) = host(&["gen-cpu-bfs", "--lib", lib.to_str().unwrap(), "--model", "trace_diehard"]);
    assert!(!ok);
    assert!(stderr.contains("cannot be used with"), "{stderr}");
}
