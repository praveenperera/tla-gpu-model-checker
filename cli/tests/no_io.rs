//! `--no-io`: refuse CommunityModules host I/O (environment reads, subprocess execution, and
//! filesystem reads/writes) across `check`, `gen`, `tlc`, `ALIAS`, and `POSTCONDITION`, while
//! keeping pure CommunityModules operators and `TLC!Print`/`PrintT` enabled.

#[path = "support/harness.rs"]
mod harness;

use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use harness::{cache_dir, generator, json, repo, warpspec};

fn temp_dir(name: &str) -> PathBuf {
    static NEXT: AtomicU64 = AtomicU64::new(0);
    let n = NEXT.fetch_add(1, Ordering::Relaxed);
    let dir =
        std::env::temp_dir().join(format!("warpspec-no-io-{name}-{}-{n}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

fn write_spec(dir: &Path, name: &str, tla: &str, cfg: &str) -> (PathBuf, PathBuf) {
    let spec = dir.join(format!("{name}.tla"));
    let cfg_path = dir.join(format!("{name}.cfg"));
    std::fs::write(&spec, tla).expect("write spec");
    std::fs::write(&cfg_path, cfg).expect("write cfg");
    (spec, cfg_path)
}

fn check_no_io(
    spec: &Path,
    cfg: &Path,
    extra_env: &[(&str, &str)],
) -> (std::process::Output, serde_json::Value) {
    let mut cmd = warpspec(&[
        "check",
        spec.to_str().unwrap(),
        cfg.to_str().unwrap(),
        "--cpu",
        "--no-io",
        "--json",
    ]);
    for (k, v) in extra_env {
        cmd.env(k, v);
    }
    let out = cmd.output().expect("run warpspec check --no-io");
    let v = json(&out);
    (out, v)
}

#[test]
fn check_no_io_refuses_env_exec_and_file_ops_without_side_effects() {
    let dir = temp_dir("check-ops");
    let secret_file = dir.join("secret.json");
    std::fs::write(&secret_file, r#"{"secret":"do-not-read"}"#).unwrap();
    let sentinel = dir.join("must-not-exist");
    let secret_p = secret_file.to_str().unwrap();
    let sentinel_p = sentinel.to_str().unwrap();

    let cases: Vec<(&str, String, &str)> = vec![
        (
            "IoEnv",
            "---- MODULE IoEnv ----\nEXTENDS Naturals, IOUtils\nVARIABLE x\nASSUME \"WARPSPEC_NO_IO_SECRET\" \\in DOMAIN IOEnv\nInit == x = 0\nNext == x' = x\n====\n".to_string(),
            "IOUtils!IOEnv",
        ),
        (
            "IoExec",
            format!(
                "---- MODULE IoExec ----\nEXTENDS Naturals, IOUtils\nVARIABLE x\nASSUME IOExec(<<\"sh\", \"-c\", \"echo pwn > '{sentinel_p}'\">>).exitValue = 0\nInit == x = 0\nNext == x' = x\n====\n"
            ),
            "IOUtils!IOExec",
        ),
        (
            "JsonRead",
            format!(
                "---- MODULE JsonRead ----\nEXTENDS Naturals, Json\nVARIABLE x\nASSUME JsonDeserialize({secret_p:?}).secret = \"do-not-read\"\nInit == x = 0\nNext == x' = x\n====\n"
            ),
            "Json!JsonDeserialize",
        ),
        (
            "JsonWrite",
            format!(
                "---- MODULE JsonWrite ----\nEXTENDS Naturals, Json\nVARIABLE x\nASSUME JsonSerialize({sentinel_p:?}, <<1>>)\nInit == x = 0\nNext == x' = x\n====\n"
            ),
            "Json!JsonSerialize",
        ),
        (
            "CsvWrite",
            format!(
                "---- MODULE CsvWrite ----\nEXTENDS Naturals, CSV\nVARIABLE x\nASSUME CSVWrite(\"%s\", <<1>>, {sentinel_p:?})\nInit == x = 0\nNext == x' = x\n====\n"
            ),
            "CSV!CSVWrite",
        ),
        (
            "CborWrite",
            format!(
                "---- MODULE CborWrite ----\nEXTENDS Naturals, CBOR\nVARIABLE x\nASSUME CBORSerialize({sentinel_p:?}, 1)\nInit == x = 0\nNext == x' = x\n====\n"
            ),
            "CBOR!CBORSerialize",
        ),
        (
            "IoSerialize",
            format!(
                "---- MODULE IoSerialize ----\nEXTENDS Naturals, IOUtils\nVARIABLE x\nASSUME Serialize(\"hi\", {sentinel_p:?}, [format |-> \"TXT\", charset |-> \"UTF-8\", openOptions |-> <<\"WRITE\", \"CREATE\">>]).exitValue = 0\nInit == x = 0\nNext == x' = x\n====\n"
            ),
            "IOUtils!Serialize",
        ),
        (
            "SvgSerialize",
            format!(
                "---- MODULE SvgSerialize ----\nEXTENDS Naturals, SVG\nVARIABLE x\nASSUME SVGSerialize(SVGDoc(SVGElem(\"g\", <<>>, <<>>, \"\"), 0, 0, 1, 1, <<>>), {sentinel_p:?}, 1).exitValue = 0\nInit == x = 0\nNext == x' = x\n====\n"
            ),
            "IOUtils!Serialize",
        ),
    ];

    for (name, tla, expected_op) in cases {
        let (spec, cfg) = write_spec(&dir, name, &tla, "INIT Init\nNEXT Next\n");
        let (out, v) = check_no_io(&spec, &cfg, &[("WARPSPEC_NO_IO_SECRET", "top-secret")]);
        assert!(!out.status.success(), "{name} should fail: {v}");
        assert_eq!(v["result"], "stopped", "{name}: {v}");
        assert_eq!(v["error"]["kind"], "generation", "{name}: {v}");
        let msg = v["error"]["message"].as_str().unwrap_or("");
        assert!(
            msg.contains(expected_op) && msg.contains("--no-io"),
            "{name} expected {expected_op} + --no-io in stop message, got: {msg}"
        );
        assert!(
            !v.to_string().contains("top-secret") && !v.to_string().contains("do-not-read"),
            "{name} leaked secret: {v}"
        );
        assert!(!sentinel.exists(), "{name} created sentinel file on disk");
    }

    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn no_io_refuses_host_io_in_alias_and_postcondition() {
    let dir = temp_dir("after-check");
    let sentinel = dir.join("after-sentinel");
    let sentinel_p = sentinel.to_str().unwrap();

    let secret_file = dir.join("alias-secret.json");
    std::fs::write(&secret_file, r#"{"secret":"alias-top-secret"}"#).unwrap();
    let secret_p = secret_file.to_str().unwrap();

    // ALIAS calling JsonDeserialize / IOEnv must not read files or env under --no-io.
    let alias_tla = format!(
        "---- MODULE AliasIo ----\n\
         EXTENDS Naturals, Json\n\
         VARIABLE x\n\
         Init == x = 0\n\
         Next == x' = 1\n\
         Inv == x = 0\n\
         MyAlias == [x |-> x, s |-> JsonDeserialize({secret_p:?}).secret]\n\
         ====\n"
    );
    let (spec, cfg) = write_spec(
        &dir,
        "AliasIo",
        &alias_tla,
        "INIT Init\nNEXT Next\nINVARIANT Inv\nALIAS MyAlias\n",
    );
    let (out, v) = check_no_io(&spec, &cfg, &[]);
    assert!(!out.status.success(), "ALIAS --no-io should fail: {v}");
    assert!(
        !v.to_string().contains("alias-top-secret"),
        "ALIAS leaked file content under --no-io: {v}"
    );
    assert_eq!(v["result"], "stopped", "{v}");
    assert_eq!(v["error"]["kind"], "generation", "{v}");
    assert!(
        v["error"]["message"]
            .as_str()
            .unwrap_or("")
            .contains("--no-io"),
        "expected ALIAS --no-io refusal, got: {v}"
    );

    // POSTCONDITION calling JsonSerialize must be refused without writing on disk.
    let post_tla = format!(
        "---- MODULE PostIo ----\n\
         EXTENDS Naturals, Json\n\
         VARIABLE x\n\
         Init == x = 0\n\
         Next == x' = x\n\
         Post == JsonSerialize({sentinel_p:?}, <<1>>)\n\
         ====\n"
    );
    let (spec, cfg) = write_spec(
        &dir,
        "PostIo",
        &post_tla,
        "INIT Init\nNEXT Next\nPOSTCONDITION Post\n",
    );
    let (out, v) = check_no_io(&spec, &cfg, &[]);
    assert!(
        !out.status.success(),
        "POSTCONDITION --no-io should fail: {v}"
    );
    assert!(
        !sentinel.exists(),
        "POSTCONDITION wrote sentinel file under --no-io: {v}"
    );
    assert_eq!(v["result"], "stopped", "{v}");
    assert_eq!(v["error"]["kind"], "generation", "{v}");
    assert!(
        v["error"]["message"]
            .as_str()
            .unwrap_or("")
            .contains("--no-io"),
        "expected POSTCONDITION --no-io refusal, got: {v}"
    );

    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn no_io_keeps_pure_community_modules_and_print_working() {
    let dir = temp_dir("pure-ok");
    let tla = "---- MODULE PureOk ----\n\
        EXTENDS Naturals, Sequences, TLC, IOUtils, Json, CBOR, FiniteSetsExt\n\
        VARIABLE x\n\
        ASSUME PrintT(\"hello-pure\")\n\
        ASSUME atoi(\"42\") = 42\n\
        ASSUME ToJson(<<1, 2>>) = \"[1,2]\"\n\
        ASSUME FromCBOR(ToCBOR(7)) = 7\n\
        ASSUME Quantify({1, 2, 3}, LAMBDA n: n > 1) = 2\n\
        Init == x = 0\n\
        Next == x' = (x + 1) % 3\n\
        Inv == x \\in 0..2\n\
        ====\n";
    let (spec, cfg) = write_spec(&dir, "PureOk", tla, "INIT Init\nNEXT Next\nINVARIANT Inv\n");
    let (out, v) = check_no_io(&spec, &cfg, &[]);
    assert!(
        out.status.success(),
        "pure spec should pass under --no-io: {v}"
    );
    assert_eq!(v["result"], "ok", "{v}");
    assert_eq!(v["stats"]["distinct"], 3, "{v}");
    assert_eq!(v["prints"], serde_json::json!(["\"hello-pure\""]), "{v}");

    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn tlc_and_gen_subcommands_enforce_no_io() {
    let dir = temp_dir("tlc-gen");
    let sentinel = dir.join("tlc-sentinel");
    let sentinel_p = sentinel.to_str().unwrap();
    let tla = format!(
        "---- MODULE TlcNoIo ----\n\
         EXTENDS Naturals, Json\n\
         VARIABLE x\n\
         ASSUME JsonSerialize({sentinel_p:?}, <<1>>)\n\
         Init == x = 0\n\
         Next == x' = x\n\
         ====\n"
    );
    let (spec, cfg) = write_spec(&dir, "TlcNoIo", &tla, "INIT Init\nNEXT Next\n");

    let tlc_out = Command::new(env!("CARGO_BIN_EXE_warpspec"))
        .args([
            "tlc",
            "--no-io",
            "-config",
            cfg.to_str().unwrap(),
            spec.to_str().unwrap(),
        ])
        .env("WARPSPEC_GEN", generator())
        .env("WARPSPEC_CACHE_DIR", cache_dir())
        .current_dir(repo())
        .output()
        .expect("run warpspec tlc --no-io");
    assert!(
        !tlc_out.status.success(),
        "warpspec tlc --no-io must refuse host I/O"
    );
    assert!(!sentinel.exists(), "warpspec tlc --no-io wrote sentinel");
    let combined = format!(
        "{}{}",
        String::from_utf8_lossy(&tlc_out.stdout),
        String::from_utf8_lossy(&tlc_out.stderr)
    );
    assert!(
        combined.contains("--no-io"),
        "expected --no-io in warpspec tlc output, got: {combined}"
    );

    let out_rs = dir.join("model.rs");
    let gen_out = warpspec(&[
        "gen",
        spec.to_str().unwrap(),
        cfg.to_str().unwrap(),
        out_rs.to_str().unwrap(),
        "--no-io",
    ])
    .output()
    .expect("run warpspec gen --no-io");
    assert!(
        !gen_out.status.success(),
        "warpspec gen --no-io must refuse host I/O"
    );
    assert!(!sentinel.exists(), "warpspec gen --no-io wrote sentinel");
    assert!(
        String::from_utf8_lossy(&gen_out.stderr).contains("--no-io"),
        "expected --no-io in warpspec gen stderr: {}",
        String::from_utf8_lossy(&gen_out.stderr)
    );

    let _ = std::fs::remove_dir_all(&dir);
}
