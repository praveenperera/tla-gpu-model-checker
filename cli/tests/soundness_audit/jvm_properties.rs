//! Java system properties: warpspec evaluates `\cdot` as TLC does only when run with
//! `-Dtlc2.tool.impl.Tool.cdot=true`, as `tlaplus/Examples` runs it, so `TLCGet` of that
//! key once answered the bare key, TLC's answer without the property, and failed the ASSUME
//! `MCCRDT` and `MCReplicatedLog` guard their `\cdot` with. It now reads the property of
//! the TLC run warpspec matches, and any other `-D` key still reads as the key. `warpspec
//! java` once skipped the `-D` options of the command line it stands in for, so
//! `-Dtlc2.tool.impl.Tool.cdot=false` still read `"true"` and passed an invariant TLC fails

use std::path::Path;
use std::process::{Command, Output};

use crate::harness::{cache_dir, counts, generator, json, run};
use crate::support::{BACKENDS, arg, write_spec};

/// TLC run with `-Dtlc2.tool.impl.Tool.cdot=true` passes both ASSUMEs: 5 generated, 3
/// distinct, depth 3
const SPEC: &str = "---- MODULE Cdot ----
EXTENDS Naturals, TLC
VARIABLE x
ASSUME TLCGet(\"-Dtlc2.tool.impl.Tool.cdot\") = \"true\"
ASSUME TLCGet(\"-Dno.such.property\") = \"-Dno.such.property\"
Init == x = 0
A == x < 3 /\\ x' = x + 1
B == x' = x + 1
Next == A \\cdot B
====
";

#[test]
fn tlcget_reads_the_cdot_property_of_the_tlc_run_warpspec_matches() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let (tla, cfg) = write_spec(
        dir.path(),
        "Cdot",
        SPEC,
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
    );
    for backend in BACKENDS {
        let out = run(&[
            "check",
            arg(&tla),
            arg(&cfg),
            "--cpu",
            "--cpu-backend",
            backend,
            "--json",
        ]);
        let v = json(&out);
        assert_eq!(out.status.code(), Some(0), "{backend}: {v}");
        assert_eq!(counts(&v), (3, 5, 3), "{backend}: {v}");
    }
}

/// `warpspec java JVM_ARGS -cp tla2tools.jar tlc2.TLC -workers 1 SPEC` in `dir` on `backend`
fn java(dir: &Path, backend: &str, jvm: &[&str], spec: &str) -> Output {
    Command::new(env!("CARGO_BIN_EXE_warpspec"))
        .arg("java")
        .args(jvm)
        .args(["-cp", "tla2tools.jar", "tlc2.TLC", "-workers", "1", spec])
        .env("WARPSPEC_GEN", generator())
        .env("WARPSPEC_CACHE_DIR", cache_dir())
        .env("WARPSPEC_NO_GPU", "1")
        .env("WARPSPEC_CPU_BACKEND", backend)
        .current_dir(dir)
        .output()
        .expect("run warpspec java")
}

/// The `-D` options of a `java` command line reach `TLCGet`: TLC 2026.11.28 run with
/// `-Dtlc2.tool.impl.Tool.cdot=false` finds the initial state violating `Inv` (exit 12), and
/// with `=true` passes (1 distinct of 2 generated). A property only the command line sets
/// reads as given, and without it the ASSUME reading it fails (exit 10), as in TLC. A spec that writes `\cdot` with the property off, which TLC then refuses
/// to evaluate (exit 75), stops with exit 1 rather than composing as with it on
#[test]
fn warpspec_java_reads_the_command_lines_system_properties() {
    let dir = tempfile::tempdir().expect("a temp dir");
    std::fs::write(
        dir.path().join("Subject.tla"),
        "---- MODULE Subject ----\nEXTENDS TLC\nVARIABLE x\nASSUME TLCGet(\"-Dmy.prop\") = \"hello\"\nInit == x = 0\nNext == UNCHANGED x\nInv == TLCGet(\"-Dtlc2.tool.impl.Tool.cdot\") = \"true\"\n====\n",
    )
    .expect("write the spec");
    std::fs::write(
        dir.path().join("Subject.cfg"),
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
    )
    .expect("write the cfg");
    std::fs::write(dir.path().join("Cdot.tla"), SPEC).expect("write the spec");
    std::fs::write(
        dir.path().join("Cdot.cfg"),
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
    )
    .expect("write the cfg");
    let text = |o: &Output| String::from_utf8_lossy(&o.stdout).into_owned();
    for backend in BACKENDS {
        let off = java(
            dir.path(),
            backend,
            &["-Dmy.prop=hello", "-Dtlc2.tool.impl.Tool.cdot=false"],
            "Subject.tla",
        );
        assert_eq!(off.status.code(), Some(12), "{backend}: {}", text(&off));
        assert!(
            text(&off).contains("Invariant Inv is violated by the initial state"),
            "{backend}: {}",
            text(&off)
        );
        let on = java(
            dir.path(),
            backend,
            &["-Dmy.prop=hello", "-Dtlc2.tool.impl.Tool.cdot=true"],
            "Subject.tla",
        );
        assert_eq!(on.status.code(), Some(0), "{backend}: {}", text(&on));
        assert!(
            text(&on).contains("2 states generated, 1 distinct states found"),
            "{backend}: {}",
            text(&on)
        );
        // without the property the ASSUME reading it fails, as TLC's does (exit 10)
        let unset = java(dir.path(), backend, &[], "Subject.tla");
        assert_eq!(unset.status.code(), Some(10), "{backend}: {}", text(&unset));
        let cdot_off = java(
            dir.path(),
            backend,
            &["-Dtlc2.tool.impl.Tool.cdot=false"],
            "Cdot.tla",
        );
        assert_eq!(
            cdot_off.status.code(),
            Some(1),
            "{backend}: {}",
            text(&cdot_off)
        );
        assert!(
            text(&cdot_off).contains("action composition"),
            "{backend}: {}",
            text(&cdot_off)
        );
        // absent `-Dtlc2.tool.impl.Tool.cdot` under `warpspec java` also refuses `\cdot`,
        // matching plain `java -cp tla2tools.jar tlc2.TLC`
        let cdot_absent = java(dir.path(), backend, &[], "Cdot.tla");
        assert_eq!(
            cdot_absent.status.code(),
            Some(1),
            "{backend}: {}",
            text(&cdot_absent)
        );
        assert!(
            text(&cdot_absent).contains("action composition"),
            "{backend}: {}",
            text(&cdot_absent)
        );
        let cdot_on = java(
            dir.path(),
            backend,
            &["-Dtlc2.tool.impl.Tool.cdot=true"],
            "Cdot.tla",
        );
        assert_eq!(
            cdot_on.status.code(),
            Some(0),
            "{backend}: {}",
            text(&cdot_on)
        );
        assert!(
            text(&cdot_on).contains("5 states generated, 3 distinct states found"),
            "{backend}: {}",
            text(&cdot_on)
        );
    }
}

/// Under `warpspec java` with no `-Dtlc2.tool.impl.Tool.cdot`, TLC's `System.getProperty`
/// returns the bare key `"-Dtlc2.tool.impl.Tool.cdot"`, so `Inv` fails on the initial state
/// `x = 0` (exit 12), while `warpspec check` (native profile) and `warpspec java` with
/// `=true` both pass (exit 0). Sharing one cache directory across all four invocations keeps
/// their generations isolated
#[test]
fn warpspec_java_without_cdot_property_matches_plain_java_and_isolates_cache() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let shared_cache = dir.path().join("cache");
    std::fs::create_dir_all(&shared_cache).expect("create cache dir");
    let (tla, cfg) = write_spec(
        dir.path(),
        "JvmNoCdot",
        "---- MODULE JvmNoCdot ----\nEXTENDS TLC\nVARIABLE x\nInit == x = 0\nNext == UNCHANGED x\nInv == TLCGet(\"-Dtlc2.tool.impl.Tool.cdot\") = \"true\"\n====\n",
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
    );
    let run_java = |backend: &str, jvm: &[&str]| -> Output {
        Command::new(env!("CARGO_BIN_EXE_warpspec"))
            .arg("java")
            .args(jvm)
            .args([
                "-cp",
                "tla2tools.jar",
                "tlc2.TLC",
                "-workers",
                "1",
                "JvmNoCdot.tla",
            ])
            .env("WARPSPEC_GEN", generator())
            .env("WARPSPEC_CACHE_DIR", &shared_cache)
            .env("WARPSPEC_NO_GPU", "1")
            .env("WARPSPEC_CPU_BACKEND", backend)
            .current_dir(dir.path())
            .output()
            .expect("run warpspec java")
    };
    let text = |o: &Output| String::from_utf8_lossy(&o.stdout).into_owned();
    for backend in BACKENDS {
        // native `warpspec check` uses the native profile (`cdot=true` -> exit 0)
        let native = Command::new(env!("CARGO_BIN_EXE_warpspec"))
            .args([
                "check",
                arg(&tla),
                arg(&cfg),
                "--cpu",
                "--cpu-backend",
                backend,
                "--json",
            ])
            .env("WARPSPEC_GEN", generator())
            .env("WARPSPEC_CACHE_DIR", &shared_cache)
            .env("WARPSPEC_NO_GPU", "1")
            .output()
            .expect("run warpspec check");
        let v = json(&native);
        assert_eq!(native.status.code(), Some(0), "{backend}: {v}");
        assert_eq!(counts(&v), (1, 2, 1), "{backend}: {v}");

        // `warpspec java` with no `-D` must NOT reuse native cache or synthesize `cdot=true`
        let absent = run_java(backend, &[]);
        assert_eq!(
            absent.status.code(),
            Some(12),
            "{backend}: {}",
            text(&absent)
        );
        assert!(
            text(&absent).contains("Invariant Inv is violated by the initial state"),
            "{backend}: {}",
            text(&absent)
        );

        // `warpspec java` with `=true` passes
        let on = run_java(backend, &["-Dtlc2.tool.impl.Tool.cdot=true"]);
        assert_eq!(on.status.code(), Some(0), "{backend}: {}", text(&on));
        assert!(
            text(&on).contains("2 states generated, 1 distinct states found"),
            "{backend}: {}",
            text(&on)
        );

        // `warpspec java` with `=false` fails again
        let off = run_java(backend, &["-Dtlc2.tool.impl.Tool.cdot=false"]);
        assert_eq!(off.status.code(), Some(12), "{backend}: {}", text(&off));
        assert!(
            text(&off).contains("Invariant Inv is violated by the initial state"),
            "{backend}: {}",
            text(&off)
        );
    }
}
