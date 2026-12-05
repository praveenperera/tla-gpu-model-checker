//! Bounded write-time auto-eviction across all managed cache areas: default 128 MiB cap,
//! `WARPSPEC_CACHE_MAX` and `--cache-max`, stale-version-first then LRU eviction, warm-hit
//! non-eviction, protection of `nvrtc/`, active locks, just-written entries, symlinks,
//! concurrent writers, and updated `warpspec cache status` / `prune`

#[path = "support/harness.rs"]
mod harness;

use std::fs::File;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::time::{Duration, SystemTime};

use harness::{counts, generator, json, stdout};
use serde_json::Value;

const HOUR: Duration = Duration::from_secs(3600);
const DAY: Duration = Duration::from_secs(86_400);

/// A simple modulo counter spec reaching `n` distinct states
fn spec(dir: &Path, name: &str, n: u32) -> PathBuf {
    let tla = dir.join(format!("{name}.tla"));
    std::fs::write(
        &tla,
        format!(
            "---- MODULE {name} ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = (x + 1) % {n}\nInRange == x < {n}\n====\n"
        ),
    )
    .unwrap();
    std::fs::write(
        dir.join(format!("{name}.cfg")),
        "INIT Init\nNEXT Next\nINVARIANT InRange\n",
    )
    .unwrap();
    tla
}

fn bare(args: &[&str]) -> Command {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_warpspec"));
    cmd.args(args)
        .env_remove("WARPSPEC_CACHE_DIR")
        .env_remove("WARPSPEC_CACHE_MAX")
        .env_remove("WARPSPEC_CODE_CACHE_MAX")
        .env_remove("WARPSPEC_ISOLATE_RUNNER")
        .env_remove("WARPSPEC_CPU_BACKEND")
        .env_remove("WARPSPEC_GEN");
    cmd
}

fn check_cmd(tla: &Path, cache: &Path) -> Command {
    let mut cmd = bare(&[
        "check",
        "--cpu",
        "--cpu-backend",
        "jit",
        "--json",
        "--cache-dir",
    ]);
    cmd.arg(cache).arg(tla).env("WARPSPEC_GEN", generator());
    cmd
}

fn run_ok(cmd: &mut Command) -> Output {
    let o = cmd.output().expect("run warpspec");
    assert!(
        o.status.success(),
        "exit {:?}\nstdout: {}\nstderr: {}",
        o.status.code(),
        stdout(&o),
        String::from_utf8_lossy(&o.stderr)
    );
    o
}

fn status_json(cache: &Path, env_max: Option<&str>) -> Value {
    let mut cmd = bare(&["cache", "status", "--json", "--cache-dir"]);
    cmd.arg(cache);
    if let Some(v) = env_max {
        cmd.env("WARPSPEC_CACHE_MAX", v);
    }
    json(&run_ok(&mut cmd))
}

/// Writes a regular file of `bytes` bytes at `root/rel` with mtime `ago` before now
fn write_aged(root: &Path, rel: &str, bytes: usize, ago: Duration) -> PathBuf {
    let path = root.join(rel);
    std::fs::create_dir_all(path.parent().unwrap()).unwrap();
    std::fs::write(&path, vec![b'a'; bytes]).unwrap();
    set_age(&path, ago);
    path
}

/// Writes a sparse file of `bytes` apparent bytes at `root/rel` with mtime `ago` before now
fn write_sparse_aged(root: &Path, rel: &str, bytes: u64, ago: Duration) -> PathBuf {
    let path = root.join(rel);
    std::fs::create_dir_all(path.parent().unwrap()).unwrap();
    let f = File::create(&path).unwrap();
    f.set_len(bytes).unwrap();
    drop(f);
    set_age(&path, ago);
    path
}

fn set_age(path: &Path, ago: Duration) {
    File::options()
        .write(true)
        .open(path)
        .unwrap()
        .set_modified(SystemTime::now() - ago)
        .unwrap();
}

#[test]
fn default_128_mib_cap_evicts_excess_managed_entries_and_protects_nvrtc() {
    let t = tempfile::tempdir().unwrap();
    let cache = t.path().join("cache");
    let big_model = write_sparse_aged(
        &cache,
        "models/11111111111111111111/model.rs",
        130 << 20,
        10 * DAY,
    );
    let nvrtc = write_sparse_aged(
        &cache,
        "nvrtc/12.9.86-linux-x86_64/lib/libnvrtc.so",
        200 << 20,
        30 * DAY,
    );

    let before = status_json(&cache, None);
    assert_eq!(before["max_bytes"], 128u64 << 20, "{before}");
    assert_eq!(before["cap"]["mode"], "bounded", "{before}");
    assert_eq!(before["managed_bytes"], 130u64 << 20, "{before}");
    assert_eq!(before["nvrtc_bytes"], 200u64 << 20, "{before}");
    assert_eq!(before["non_evicted_bytes"], 200u64 << 20, "{before}");

    let tla = spec(t.path(), "DefaultCap", 6);
    let out = json(&run_ok(&mut check_cmd(&tla, &cache)));
    assert_eq!(counts(&out).0, 6);

    assert!(
        !big_model.exists(),
        "130 MiB old model should be evicted under 128 MiB default cap"
    );
    assert!(nvrtc.exists(), "nvrtc/ must never be evicted");

    let after = status_json(&cache, None);
    assert!(
        after["managed_bytes"].as_u64().unwrap() <= 128 << 20,
        "managed bytes exceeded 128 MiB default cap: {after}"
    );
    assert_eq!(after["nvrtc_bytes"], 200u64 << 20, "{after}");
}

#[test]
fn write_time_eviction_covers_all_managed_areas_and_stale_versions_first() {
    let t = tempfile::tempdir().unwrap();
    let cache = t.path().join("cache");

    // stale versions and dead partials across managed areas
    let stale_runtime = write_aged(
        &cache,
        "runtime/0000000000000000/host/Cargo.toml",
        4096,
        DAY,
    );
    let stale_bundled = write_aged(
        &cache,
        "bundled/0000000000000000/gen/modules/Bags.tla",
        4096,
        DAY,
    );
    let stale_target = write_aged(&cache, "targets/0000000000000000/release/host", 8192, DAY);
    let legacy_tag = write_aged(&cache, "target/CACHEDIR.TAG", 64, DAY);
    let legacy_bin = write_aged(&cache, "target/release/host", 8192, DAY);
    let stale_code = write_aged(
        &cache,
        &format!("code/0000000000000000-{}.wscode", "a".repeat(40)),
        4096,
        DAY,
    );
    let dead_input_partial = write_aged(
        &cache,
        &format!("inputs/{}.json.partial-99", "b".repeat(64)),
        1024,
        2 * HOUR,
    );
    let dead_ptx_tmp = write_aged(
        &cache,
        "ptx/22222222222222222222.ptx.99.tmp",
        1024,
        2 * HOUR,
    );

    // live partial files (brand new) must survive
    let live_input_partial = write_aged(
        &cache,
        &format!("inputs/{}.json.partial-88", "c".repeat(64)),
        512,
        Duration::ZERO,
    );
    let live_ptx_tmp = write_aged(
        &cache,
        "ptx/33333333333333333333.ptx.88.tmp",
        512,
        Duration::ZERO,
    );

    // old LRU entries across every managed area
    let old_model = write_aged(
        &cache,
        "models/aaaaaaaaaaaaaaaaaaaa/model.rs",
        16_384,
        30 * DAY,
    );
    let _old_zero = write_aged(
        &cache,
        "models/aaaaaaaaaaaaaaaaaaaa/zero/1234567890abcdef1234/model.json",
        4096,
        30 * DAY,
    );
    let old_metal_dir = write_aged(
        &cache,
        "models/bbbbbbbbbbbbbbbbbbbb/0123456789abcdef-0123456789abcdef01234567.metalarchive",
        16_384,
        25 * DAY,
    );
    let old_input = write_aged(
        &cache,
        &format!("inputs/{}.json", "d".repeat(64)),
        8192,
        24 * DAY,
    );
    let old_ptx = write_aged(&cache, "ptx/44444444444444444444.ptx", 8192, 23 * DAY);
    let old_cuda = write_aged(&cache, "cuda/55555555555555555555.cubin", 8192, 22 * DAY);
    let old_digest = write_aged(
        &cache,
        &format!("digests/{}", "e".repeat(32)),
        8192,
        21 * DAY,
    );
    let old_oxide = write_aged(
        &cache,
        "target-oxide/sm_120/release/lib.a",
        16_384,
        20 * DAY,
    );

    // non-evicted entries must survive
    let nvrtc = write_aged(
        &cache,
        "nvrtc/12.9.86-linux-x86_64/lib/libnvrtc.so",
        32_768,
        40 * DAY,
    );
    let tmp_dir = write_aged(&cache, "tmp/gen-123-456-0/model.rs", 256, 5 * DAY);
    let spill_dir = write_aged(&cache, "spill/warpspec-spill-123-456/chunk", 256, 5 * DAY);
    let foreign = write_aged(&cache, "notes.txt", 32, 60 * DAY);

    let tla = spec(t.path(), "AllAreas", 5);
    let out = json(&run_ok(
        check_cmd(&tla, &cache).env("WARPSPEC_CACHE_MAX", "1K"),
    ));
    assert_eq!(counts(&out).0, 5);
    assert_eq!(out["cache"]["hit"], false);

    // all stale version dirs and dead partials are gone (including legacy target/)
    for gone in [
        &stale_runtime,
        &stale_bundled,
        &stale_target,
        &legacy_tag,
        &legacy_bin,
        &stale_code,
        &dead_input_partial,
        &dead_ptx_tmp,
    ] {
        assert!(!gone.exists(), "stale entry survived: {}", gone.display());
    }
    assert!(
        !cache.join("target").exists(),
        "empty legacy target/ directory survived"
    );

    // all old LRU entries across every managed area are evicted
    for gone in [
        &old_model,
        &old_metal_dir,
        &old_input,
        &old_ptx,
        &old_cuda,
        &old_digest,
        &old_oxide,
    ] {
        assert!(!gone.exists(), "old LRU entry survived: {}", gone.display());
    }

    // non-evicted areas, live partials, and active bundled survive
    for kept in [
        &nvrtc,
        &tmp_dir,
        &spill_dir,
        &foreign,
        &live_input_partial,
        &live_ptx_tmp,
    ] {
        assert!(
            kept.exists(),
            "protected entry was evicted: {}",
            kept.display()
        );
    }

    // just-written model and code survive and serve the next warm check
    let warm = json(&run_ok(
        check_cmd(&tla, &cache).env("WARPSPEC_CACHE_MAX", "1K"),
    ));
    assert_eq!(counts(&warm).0, 5);
    assert_eq!(warm["cache"]["hit"], true, "{warm}");
    assert_eq!(warm["cache"]["inputs_hit"], true, "{warm}");
}

#[test]
fn just_written_entry_survives_when_larger_than_cap_and_zero_cap() {
    let t = tempfile::tempdir().unwrap();
    let cache = t.path().join("cache");
    let old = write_aged(
        &cache,
        "models/12121212121212121212/model.rs",
        4096,
        10 * DAY,
    );

    let first_spec = spec(t.path(), "TinyCap", 4);
    let first = json(&run_ok(
        check_cmd(&first_spec, &cache).args(["--cache-max", "1"]),
    ));
    assert_eq!(counts(&first).0, 4);
    assert!(
        !old.exists(),
        "old model should be evicted under --cache-max 1"
    );

    // the just-written entry exceeds 1 byte yet survived, so a repeat check hits it
    let warm = json(&run_ok(
        check_cmd(&first_spec, &cache).args(["--cache-max", "1"]),
    ));
    assert_eq!(warm["cache"]["hit"], true, "{warm}");
    assert_eq!(warm["cache"]["inputs_hit"], true, "{warm}");
    let first_dir = PathBuf::from(first["cache"]["dir"].as_str().unwrap());
    assert!(first_dir.is_dir());

    // WARPSPEC_CACHE_MAX=0 evicts the previous spec's model while keeping the newly written one
    let second_spec = spec(t.path(), "ZeroCap", 7);
    let second = json(&run_ok(
        check_cmd(&second_spec, &cache).env("WARPSPEC_CACHE_MAX", "0"),
    ));
    assert_eq!(counts(&second).0, 7);
    assert!(
        !first_dir.exists(),
        "previous model should be evicted under WARPSPEC_CACHE_MAX=0"
    );
    let second_dir = PathBuf::from(second["cache"]["dir"].as_str().unwrap());
    assert!(
        second_dir.is_dir(),
        "just-written model must survive under WARPSPEC_CACHE_MAX=0"
    );
}

#[test]
fn unlimited_disables_eviction_and_invalid_cap_fails_explicitly() {
    let t = tempfile::tempdir().unwrap();
    let cache = t.path().join("cache");
    let huge = write_sparse_aged(
        &cache,
        "models/99999999999999999999/model.rs",
        200 << 20,
        30 * DAY,
    );
    let tla = spec(t.path(), "Unlimited", 5);

    let out = json(&run_ok(
        check_cmd(&tla, &cache).env("WARPSPEC_CACHE_MAX", "unlimited"),
    ));
    assert_eq!(counts(&out).0, 5);
    assert!(
        huge.exists(),
        "unlimited cap must not evict existing entries"
    );

    let st = status_json(&cache, Some("unlimited"));
    assert_eq!(st["cap"]["mode"], "unlimited", "{st}");
    assert_eq!(st["max_bytes"], Value::Null, "{st}");

    // invalid WARPSPEC_CACHE_MAX fails check with exit 1 and reports invalid in status
    let bad = check_cmd(&tla, &cache)
        .env("WARPSPEC_CACHE_MAX", "5Q")
        .output()
        .unwrap();
    assert_eq!(bad.status.code(), Some(1), "stdout: {}", stdout(&bad));
    assert!(
        stdout(&bad).contains("WARPSPEC_CACHE_MAX"),
        "expected WARPSPEC_CACHE_MAX in error: {}",
        stdout(&bad)
    );

    let bad_flag = check_cmd(&tla, &cache)
        .args(["--cache-max", "not-a-size"])
        .output()
        .unwrap();
    assert_eq!(bad_flag.status.code(), Some(1));

    let bad_status = status_json(&cache, Some("5Q"));
    assert_eq!(bad_status["cap"]["mode"], "invalid", "{bad_status}");
    assert!(
        bad_status["cap"]["error"]
            .as_str()
            .unwrap()
            .contains("WARPSPEC_CACHE_MAX"),
        "{bad_status}"
    );
}

#[test]
fn warm_hit_never_evicts_even_when_cache_exceeds_cap() {
    let t = tempfile::tempdir().unwrap();
    let cache = t.path().join("cache");
    let spec_a = spec(t.path(), "WarmA", 5);

    let cold = json(&run_ok(&mut check_cmd(&spec_a, &cache)));
    assert_eq!(cold["cache"]["hit"], false);
    assert_eq!(counts(&cold).0, 5);

    // plant oversized + stale entries AFTER warming spec A
    let huge_model = write_sparse_aged(
        &cache,
        "models/77777777777777777777/model.rs",
        200 << 20,
        20 * DAY,
    );
    let stale_target = write_aged(&cache, "targets/0000000000000000/release/host", 8192, DAY);
    let stale_ptx = write_aged(&cache, "ptx/88888888888888888888.ptx", 4096, DAY);
    let stale_code = write_aged(
        &cache,
        &format!("code/0000000000000000-{}.wscode", "f".repeat(40)),
        4096,
        DAY,
    );

    // warm hit under default 128 MiB cap AND under --cache-max 1 must NOT scan or evict
    for extra in [&[][..], &["--cache-max", "1"][..]] {
        let warm = json(&run_ok(check_cmd(&spec_a, &cache).args(extra)));
        assert_eq!(warm["cache"]["hit"], true, "{warm}");
        assert_eq!(warm["cache"]["inputs_hit"], true, "{warm}");
        assert_eq!(counts(&warm).0, 5);
        assert!(huge_model.exists(), "warm hit evicted models/");
        assert!(stale_target.exists(), "warm hit evicted targets/");
        assert!(stale_ptx.exists(), "warm hit evicted ptx/");
        assert!(stale_code.exists(), "warm hit evicted code/");
    }

    // a cold check of a different spec writes and DOES trigger eviction
    let spec_b = spec(t.path(), "ColdB", 6);
    let cold_b = json(&run_ok(&mut check_cmd(&spec_b, &cache)));
    assert_eq!(counts(&cold_b).0, 6);
    assert!(!huge_model.exists(), "write should evict 200 MiB model");
    assert!(!stale_target.exists(), "write should evict stale target");
    assert!(!stale_code.exists(), "write should evict stale code");
}

#[test]
fn active_locks_protect_targets_runtimes_models_and_lock_files() {
    let t = tempfile::tempdir().unwrap();
    let cache = t.path().join("cache");

    let stale_target = write_aged(&cache, "targets/0000000000000000/release/host", 8192, DAY);
    let oxide_target = write_aged(&cache, "target-oxide/sm_120/release/lib.a", 8192, DAY);
    let stale_runtime = write_aged(
        &cache,
        "runtime/0000000000000000/host/Cargo.toml",
        4096,
        DAY,
    );
    let stale_bundled = write_aged(
        &cache,
        "bundled/0000000000000000/gen/modules/Bags.tla",
        4096,
        DAY,
    );
    let locked_model = write_aged(
        &cache,
        "models/aaaaaaaaaaaaaaaaaaaa/model.rs",
        8192,
        10 * DAY,
    );
    let nvrtc_lock = write_aged(&cache, "nvrtc/install.lock", 0, 10 * DAY);

    // hold active locks simulating concurrent build, runtime install, and running model check
    let build_lock_path = cache.join("build.lock");
    let build_lock = File::options()
        .create(true)
        .truncate(false)
        .write(true)
        .open(&build_lock_path)
        .unwrap();
    build_lock.lock().unwrap();

    let rt_lock_path = cache.join("runtime-0000000000000000.lock");
    let rt_lock = File::options()
        .create(true)
        .truncate(false)
        .write(true)
        .open(&rt_lock_path)
        .unwrap();
    rt_lock.lock().unwrap();

    // a running check holds its model's lock, beside the directory, shared
    let model_lock = File::options()
        .create(true)
        .truncate(false)
        .write(true)
        .open(cache.join("models/aaaaaaaaaaaaaaaaaaaa.lock"))
        .unwrap();
    model_lock.lock_shared().unwrap();

    let first = spec(t.path(), "LockedOne", 4);
    let out = json(&run_ok(
        check_cmd(&first, &cache).args(["--cache-max", "0"]),
    ));
    assert_eq!(counts(&out).0, 4);

    // every locked target/runtime/model must survive
    assert!(stale_target.exists(), "locked build target was evicted");
    assert!(oxide_target.exists(), "locked oxide target was evicted");
    assert!(stale_runtime.exists(), "locked runtime was evicted");
    assert!(stale_bundled.exists(), "locked bundled was evicted");
    assert!(locked_model.exists(), "in-use model was evicted");

    // release all locks and run another cold write under --cache-max 0
    drop(build_lock);
    drop(rt_lock);
    drop(model_lock);

    let second = spec(t.path(), "UnlockedTwo", 5);
    let out = json(&run_ok(
        check_cmd(&second, &cache).args(["--cache-max", "0"]),
    ));
    assert_eq!(counts(&out).0, 5);

    assert!(!stale_target.exists(), "unlocked stale target survived");
    assert!(!oxide_target.exists(), "unlocked oxide target survived");
    assert!(!stale_runtime.exists(), "unlocked stale runtime survived");
    assert!(!stale_bundled.exists(), "unlocked stale bundled survived");
    assert!(!locked_model.exists(), "unlocked model survived");
    #[cfg(unix)]
    assert!(
        !cache.join("models/aaaaaaaaaaaaaaaaaaaa.lock").exists(),
        "an evicted model's lock file stayed behind"
    );

    // all lock files remain intact
    for lock in [
        cache.join("cache.lock"),
        cache.join("evict.lock"),
        build_lock_path,
        rt_lock_path,
        cache.join("code/write.lock"),
        nvrtc_lock,
    ] {
        assert!(lock.exists(), "lock file was removed: {}", lock.display());
    }
}

#[cfg(unix)]
#[test]
fn symlinks_are_never_followed_or_deleted_by_eviction_or_prune() {
    use std::os::unix::fs::symlink;

    let t = tempfile::tempdir().unwrap();
    let cache = t.path().join("cache");
    let outside = t.path().join("outside");
    std::fs::create_dir_all(&outside).unwrap();
    let secret = outside.join("secret.txt");
    std::fs::write(&secret, "do not touch").unwrap();

    let links = [
        cache.join("models/11111111111111111111"),
        cache.join(format!("inputs/{}.json", "1".repeat(64))),
        cache.join(format!("code/0000000000000000-{}.wscode", "1".repeat(40))),
        cache.join("ptx/11111111111111111111.ptx"),
        cache.join("cuda/11111111111111111111.cubin"),
        cache.join(format!("digests/{}", "1".repeat(32))),
        cache.join("targets/0000000000000000"),
    ];
    for (idx, link) in links.iter().enumerate() {
        std::fs::create_dir_all(link.parent().unwrap()).unwrap();
        let target = if idx == 0 || idx == links.len() - 1 {
            &outside
        } else {
            &secret
        };
        symlink(target, link).unwrap();
    }

    let tla = spec(t.path(), "SymCheck", 4);
    let out = json(&run_ok(check_cmd(&tla, &cache).args(["--cache-max", "0"])));
    assert_eq!(counts(&out).0, 4);

    let prune_out = json(&run_ok(
        bare(&[
            "cache",
            "prune",
            "--max-bytes",
            "0",
            "--json",
            "--cache-dir",
        ])
        .arg(&cache),
    ));
    assert_eq!(prune_out["refused"], Value::Null);

    assert_eq!(std::fs::read_to_string(&secret).unwrap(), "do not touch");
    for link in &links {
        assert!(
            std::fs::symlink_metadata(link).is_ok(),
            "symlink was removed: {}",
            link.display()
        );
    }

    let st = status_json(&cache, None);
    let other = st["areas"]
        .as_array()
        .unwrap()
        .iter()
        .find(|a| a["name"] == "other")
        .expect("symlinks reported under other");
    assert_eq!(other["managed"], false);
    assert_eq!(other["entries"], links.len() as u64, "{other}");
}

#[test]
fn concurrent_checks_under_tight_cap_all_succeed() {
    let t = tempfile::tempdir().unwrap();
    let cache = t.path().join("cache");
    let specs: Vec<(PathBuf, u64)> = (0..6)
        .map(|k| (spec(t.path(), &format!("Conc{k}"), 5 + k), u64::from(5 + k)))
        .collect();
    let children: Vec<_> = specs
        .iter()
        .map(|(tla, _)| {
            check_cmd(tla, &cache)
                .args(["--cache-max", "1"])
                .stdout(std::process::Stdio::piped())
                .stderr(std::process::Stdio::piped())
                .spawn()
                .expect("spawn warpspec check")
        })
        .collect();
    for (child, (_, expected)) in children.into_iter().zip(specs.iter()) {
        let out = child.wait_with_output().unwrap();
        assert!(
            out.status.success(),
            "concurrent check failed: {}\n{}",
            stdout(&out),
            String::from_utf8_lossy(&out.stderr)
        );
        let v = json(&out);
        assert_eq!(counts(&v).0, *expected, "{v}");
    }
}

#[test]
fn cache_prune_uses_configured_cap_and_covers_all_managed_areas() {
    let t = tempfile::tempdir().unwrap();
    let cache = t.path().join("cache");
    // warm one spec so the active bundled/<hash>/ exists
    let tla = spec(t.path(), "PruneAll", 5);
    run_ok(&mut check_cmd(&tla, &cache));

    let active_bundled: Vec<PathBuf> = std::fs::read_dir(cache.join("bundled"))
        .unwrap()
        .map(|e| e.unwrap().path())
        .collect();
    assert_eq!(active_bundled.len(), 1, "{active_bundled:?}");

    let stale_bundled = write_aged(&cache, "bundled/0000000000000000/Bags.tla", 4096, DAY);
    let stale_runtime = write_aged(&cache, "runtime/0000000000000000/Cargo.toml", 4096, DAY);
    let stale_target = write_aged(&cache, "targets/0000000000000000/lib.rlib", 8192, DAY);
    let oxide = write_aged(&cache, "target-oxide/sm_120/lib.rlib", 4096, 5 * DAY);
    let ptx = write_aged(&cache, "ptx/11111111111111111111.ptx", 4096, 5 * DAY);
    let cuda = write_aged(&cache, "cuda/22222222222222222222.cubin", 4096, 5 * DAY);
    let digest = write_aged(
        &cache,
        &format!("digests/{}", "a".repeat(32)),
        4096,
        5 * DAY,
    );
    let nvrtc = write_aged(
        &cache,
        "nvrtc/12.9.86-linux-x86_64/lib/libnvrtc.so",
        8192,
        30 * DAY,
    );

    // bare `warpspec cache prune` with WARPSPEC_CACHE_MAX=100 prunes all managed areas down to 100 B
    let mut cmd = bare(&["cache", "prune", "--json", "--cache-dir"]);
    cmd.arg(&cache).env("WARPSPEC_CACHE_MAX", "100");
    let v = json(&run_ok(&mut cmd));
    assert_eq!(v["max_bytes"], 100, "{v}");
    assert!(v["removed_count"].as_u64().unwrap() >= 7, "{v}");

    for gone in [
        &stale_bundled,
        &stale_runtime,
        &stale_target,
        &oxide,
        &ptx,
        &cuda,
        &digest,
    ] {
        assert!(
            !gone.exists(),
            "prune left managed entry: {}",
            gone.display()
        );
    }
    assert!(
        active_bundled[0].exists(),
        "prune must preserve active bundled/<hash>/"
    );
    assert!(nvrtc.exists(), "prune must never remove nvrtc/");

    // bare `warpspec cache prune` with WARPSPEC_CACHE_MAX=unlimited refuses cleanly
    let o = bare(&["cache", "prune", "--json", "--cache-dir"])
        .arg(&cache)
        .env("WARPSPEC_CACHE_MAX", "unlimited")
        .output()
        .unwrap();
    assert_eq!(o.status.code(), Some(1), "{}", stdout(&o));
    assert!(
        json(&o)["error"]
            .as_str()
            .unwrap()
            .contains("WARPSPEC_CACHE_MAX"),
        "{}",
        stdout(&o)
    );
}

/// A model directory a concurrent check is still writing (no `model.rs` yet, only its partial
/// copy) is held by that check's `models/<key>.lock` from before the directory existed, so
/// eviction under `--cache-max 0` never removes it out from under the writer
#[test]
fn a_model_being_written_survives_eviction_by_another_check() {
    let t = tempfile::tempdir().unwrap();
    let cache = t.path().join("cache");
    let key = "bbbbbbbbbbbbbbbbbbbb";
    let lock_path = cache.join(format!("models/{key}.lock"));
    std::fs::create_dir_all(lock_path.parent().unwrap()).unwrap();
    let writer = File::options()
        .create(true)
        .truncate(false)
        .write(true)
        .open(&lock_path)
        .unwrap();
    writer.lock_shared().unwrap();
    let partial = write_aged(
        &cache,
        &format!("models/{key}/model.partial-4242"),
        8192,
        10 * DAY,
    );

    let tla = spec(t.path(), "WhileWriting", 4);
    let out = json(&run_ok(check_cmd(&tla, &cache).args(["--cache-max", "0"])));
    assert_eq!(counts(&out).0, 4);
    assert!(partial.exists(), "a model being written was evicted");
    assert!(lock_path.exists(), "a held model lock was removed");

    // once the writer is gone, the next cold write evicts the abandoned directory and its lock
    drop(writer);
    let tla = spec(t.path(), "AfterWriting", 5);
    let out = json(&run_ok(check_cmd(&tla, &cache).args(["--cache-max", "0"])));
    assert_eq!(counts(&out).0, 5);
    assert!(!partial.exists(), "an unheld abandoned model survived");
    #[cfg(unix)]
    assert!(
        !lock_path.exists(),
        "an evicted model's lock file stayed behind"
    );
}

/// `cache prune` holds the same managed bytes to the cap as `cache status` and write-time
/// eviction: an active `runtime/<hash>/` it never removes still counts, so a removable model
/// that puts the total over the cap goes, and the bytes left match `cache status`
#[test]
fn prune_counts_retained_active_runtime_toward_the_cap() {
    let t = tempfile::tempdir().unwrap();
    // a warm check names the running binary's runtime hash
    let warm = t.path().join("warm");
    let tla = spec(t.path(), "PruneHash", 3);
    run_ok(check_cmd(&tla, &warm).args(["--cache-max", "unlimited"]));
    let hashes: Vec<String> = std::fs::read_dir(warm.join("bundled"))
        .unwrap()
        .map(|e| e.unwrap().file_name().to_string_lossy().into_owned())
        .collect();
    assert_eq!(hashes.len(), 1, "{hashes:?}");

    let cache = t.path().join("cache");
    let retained = write_aged(
        &cache,
        &format!("runtime/{}/retained-source", hashes[0]),
        100,
        DAY,
    );
    let model = write_aged(
        &cache,
        &format!("models/{}/model.rs", "1".repeat(20)),
        50,
        HOUR,
    );
    assert_eq!(status_json(&cache, Some("100"))["managed_bytes"], 150);

    let mut cmd = bare(&["cache", "prune", "--json", "--cache-dir"]);
    cmd.arg(&cache).env("WARPSPEC_CACHE_MAX", "100");
    let v = json(&run_ok(&mut cmd));
    assert_eq!(v["max_bytes"], 100, "{v}");
    assert_eq!(v["removed_count"], 1, "{v}");
    assert_eq!(v["freed_bytes"], 50, "{v}");
    assert_eq!(v["remaining_count"], 1, "{v}");
    assert_eq!(v["remaining_bytes"], 100, "{v}");
    assert!(!model.exists(), "prune kept a removable model over the cap");
    assert!(retained.exists(), "prune removed the active runtime");

    let after = status_json(&cache, Some("100"));
    assert_eq!(after["managed_bytes"], v["remaining_bytes"], "{after}");
}
