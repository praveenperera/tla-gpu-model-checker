//! `warpspec cache status|clean|prune` over caches laid out as checks leave them, and
//! `warpspec doctor` on this machine and with a generator that is not there

#[path = "support/harness.rs"]
mod harness;

use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::time::{Duration, SystemTime};

use harness::{generator, json, stdout};
use serde_json::Value;

const DAY: u64 = 86_400;

/// `warpspec` with no inherited cache or generator settings
fn bare(args: &[&str]) -> Command {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_warpspec"));
    cmd.args(args)
        .env_remove("WARPSPEC_CACHE_DIR")
        .env_remove("WARPSPEC_GEN")
        .env_remove("WARPSPEC_NO_GPU");
    cmd
}

fn cache(args: &[&str], dir: &Path) -> Output {
    bare(args)
        .arg("--cache-dir")
        .arg(dir)
        .output()
        .expect("run warpspec cache")
}

fn ok(o: &Output) {
    assert!(
        o.status.success(),
        "exit {:?}\nstdout: {}\nstderr: {}",
        o.status.code(),
        stdout(o),
        String::from_utf8_lossy(&o.stderr)
    );
}

/// A file of `bytes` bytes at `dir/rel`, last modified `days_ago` days before now
fn file(dir: &Path, rel: &str, bytes: usize, days_ago: u64) -> PathBuf {
    let path = dir.join(rel);
    std::fs::create_dir_all(path.parent().unwrap()).unwrap();
    std::fs::write(&path, vec![b'x'; bytes]).unwrap();
    let when = SystemTime::now() - Duration::from_secs(days_ago * DAY);
    std::fs::File::options()
        .write(true)
        .open(&path)
        .unwrap()
        .set_modified(when)
        .unwrap();
    path
}

/// A cache as checks leave it: three models used 30, 10 and 1 days ago, their generator
/// records, a build directory, kernels, a downloaded NVRTC, scratch, locks, and a file
/// warpspec does not write
fn populated() -> tempfile::TempDir {
    let t = tempfile::tempdir().unwrap();
    let d = t.path();
    file(d, "models/old/model.rs", 1000, 30);
    file(d, "models/old/source.txt", 24, 30);
    file(d, "models/mid/model.rs", 2000, 10);
    file(d, "models/new/model.rs", 4000, 1);
    file(d, "models/new/zero/abc/model.c", 500, 1);
    file(d, "inputs/k1.json", 100, 30);
    file(d, "targets/h1/release/runner", 8000, 5);
    file(d, "ptx/m1.ptx", 300, 5);
    file(d, "nvrtc/12.9.86-linux-x86_64/lib/libnvrtc.so", 7000, 20);
    file(d, "tmp/scratch-1/x", 10, 2);
    file(d, "build.lock", 0, 2);
    file(d, "runtime-0123.lock", 0, 2);
    file(d, "notes.txt", 5, 40);
    t
}

const POPULATED_BYTES: u64 = 1000 + 24 + 2000 + 4000 + 500 + 100 + 8000 + 300 + 7000 + 10 + 5;

fn area<'a>(status: &'a Value, name: &str) -> &'a Value {
    status["areas"]
        .as_array()
        .unwrap()
        .iter()
        .find(|a| a["name"] == name)
        .unwrap_or_else(|| panic!("no area {name} in {status}"))
}

#[test]
fn status_reports_an_empty_or_missing_cache() {
    let t = tempfile::tempdir().unwrap();
    let missing = t.path().join("nope");
    let o = cache(&["cache", "status", "--json"], &missing);
    ok(&o);
    let v = json(&o);
    assert_eq!(v["exists"], false);
    assert_eq!(v["total_bytes"], 0);
    assert_eq!(v["entries"], 0);
    assert_eq!(v["oldest"], Value::Null);
    assert_eq!(v["areas"], serde_json::json!([]));
    assert!(!missing.exists(), "status created the cache directory");

    let o = cache(&["cache", "status"], &missing);
    ok(&o);
    assert!(stdout(&o).contains("does not exist yet"), "{}", stdout(&o));

    let o = cache(&["cache", "status", "--json"], t.path());
    ok(&o);
    let v = json(&o);
    assert_eq!(v["exists"], true);
    assert_eq!(v["total_bytes"], 0);
    assert_eq!(v["models"], 0);
}

#[test]
fn status_reports_a_populated_cache_by_area() {
    let t = populated();
    let o = cache(&["cache", "status", "--json"], t.path());
    ok(&o);
    let v = json(&o);
    assert_eq!(v["cache_dir"], t.path().to_str().unwrap());
    assert_eq!(v["total_bytes"], POPULATED_BYTES);
    assert_eq!(v["total_files"], 13);
    assert_eq!(v["models"], 3);
    // three models and a record, a target, a kernel, an NVRTC, a scratch dir, two locks and
    // the stray file
    assert_eq!(v["entries"], 11);
    let models = area(&v, "models");
    assert_eq!(models["bytes"], 1000 + 24 + 2000 + 4000 + 500 + 100);
    assert_eq!(models["entries"], 4);
    assert_eq!(models["dirs"], serde_json::json!(["inputs", "models"]));
    assert_eq!(area(&v, "build")["bytes"], 8000);
    assert_eq!(area(&v, "kernels")["bytes"], 300);
    assert_eq!(area(&v, "nvrtc")["bytes"], 7000);
    assert_eq!(area(&v, "locks")["entries"], 2);
    assert_eq!(area(&v, "other")["bytes"], 5);

    let now = SystemTime::now()
        .duration_since(SystemTime::UNIX_EPOCH)
        .unwrap()
        .as_secs();
    let oldest = v["oldest"]["unix"].as_u64().unwrap();
    let newest = v["newest"]["unix"].as_u64().unwrap();
    assert!(oldest.abs_diff(now - 40 * DAY) < 60, "oldest {oldest}");
    assert!(newest.abs_diff(now - DAY) < 60, "newest {newest}");
    assert!(v["oldest"]["utc"].as_str().unwrap().ends_with('Z'));

    let o = cache(&["cache", "status"], t.path());
    ok(&o);
    let text = stdout(&o);
    assert!(text.contains("3 models"), "{text}");
    assert!(text.contains("nvrtc"), "{text}");
    assert!(text.contains("oldest entry: "), "{text}");
}

fn removed_names(v: &Value) -> Vec<String> {
    v["removed"]
        .as_array()
        .unwrap()
        .iter()
        .map(|r| {
            Path::new(r["path"].as_str().unwrap())
                .file_name()
                .unwrap()
                .to_string_lossy()
                .into_owned()
        })
        .collect()
}

#[test]
fn prune_by_bytes_evicts_least_recently_used_models() {
    let t = populated();
    let models = t.path().join("models");
    // the models take 7524 bytes; under 5000 only the newest (4500) stays
    let o = cache(
        &[
            "cache",
            "prune",
            "--max-bytes",
            "5000",
            "--dry-run",
            "--json",
        ],
        t.path(),
    );
    ok(&o);
    let v = json(&o);
    assert_eq!(v["dry_run"], true);
    assert_eq!(removed_names(&v), ["old", "mid"]);
    assert_eq!(v["freed_bytes"], 1024 + 2000);
    assert_eq!(v["remaining_count"], 1);
    assert_eq!(v["remaining_bytes"], 4500);
    assert!(models.join("old").exists() && models.join("mid").exists());

    let o = cache(&["cache", "prune", "--max-bytes", "5000"], t.path());
    ok(&o);
    assert!(stdout(&o).contains("removed 2 models"), "{}", stdout(&o));
    assert!(!models.join("old").exists());
    assert!(!models.join("mid").exists());
    assert!(models.join("new/zero/abc/model.c").exists());
    // pruning touches only models
    assert!(t.path().join("targets/h1").exists());
    assert!(t.path().join("inputs/k1.json").exists());

    // within the limit already: nothing to do
    let o = cache(&["cache", "prune", "--max-bytes", "1M", "--json"], t.path());
    ok(&o);
    let v = json(&o);
    assert_eq!(v["removed_count"], 0);
    assert_eq!(v["max_bytes"], 1 << 20);
}

#[test]
fn prune_by_age_evicts_models_unused_that_long() {
    let t = populated();
    let o = cache(&["cache", "prune", "--max-age", "7", "--json"], t.path());
    ok(&o);
    let v = json(&o);
    assert_eq!(v["max_age_days"], 7);
    assert_eq!(removed_names(&v), ["old", "mid"]);
    assert_eq!(v["removed_count"], 2);
    assert_eq!(v["freed_bytes"], 3024);
    let models = t.path().join("models");
    assert!(!models.join("old").exists() && !models.join("mid").exists());
    assert!(models.join("new").exists());

    let o = bare(&["cache", "prune", "--max-age", "1", "--max-bytes", "1"])
        .output()
        .unwrap();
    assert!(!o.status.success(), "--max-age and --max-bytes together");
}

#[test]
fn clean_keeps_nvrtc_locks_and_foreign_files_by_default() {
    let t = populated();
    let d = t.path();
    let o = cache(&["cache", "clean", "--json"], d);
    ok(&o);
    let v = json(&o);
    for gone in ["models", "inputs", "targets", "ptx", "tmp"] {
        assert!(!d.join(gone).exists(), "{gone} survived");
    }
    for kept in ["nvrtc", "build.lock", "runtime-0123.lock", "notes.txt"] {
        assert!(d.join(kept).exists(), "{kept} was removed");
    }
    assert!(!v["areas"].as_array().unwrap().contains(&"nvrtc".into()));
    assert_eq!(v["removed_count"], 5);
    assert_eq!(v["freed_bytes"], POPULATED_BYTES - 7000 - 5);

    let o = cache(&["cache", "clean", "--nvrtc"], d);
    ok(&o);
    assert!(stdout(&o).contains("removed 1 entries"), "{}", stdout(&o));
    assert!(!d.join("nvrtc").exists());
    assert!(d.join("notes.txt").exists());
}

#[test]
fn clean_picks_areas_and_tolerates_a_missing_cache() {
    let t = populated();
    let d = t.path();
    let o = cache(&["cache", "clean", "--models", "--json"], d);
    ok(&o);
    assert_eq!(json(&o)["areas"], serde_json::json!(["models"]));
    assert!(!d.join("models").exists() && !d.join("inputs").exists());
    assert!(d.join("targets").exists() && d.join("ptx").exists());

    let o = cache(&["cache", "clean", "--target"], d);
    ok(&o);
    assert!(!d.join("targets").exists() && d.join("ptx").exists());

    let o = cache(&["cache", "clean", "--all"], d);
    ok(&o);
    assert!(!d.join("nvrtc").exists() && !d.join("ptx").exists());
    assert!(d.join("build.lock").exists() && d.join("notes.txt").exists());

    let missing = d.join("nope");
    let o = cache(&["cache", "clean", "--json"], &missing);
    ok(&o);
    let v = json(&o);
    assert_eq!(v["exists"], false);
    assert_eq!(v["removed_count"], 0);
    assert!(!missing.exists());
    let o = cache(&["cache", "clean"], &missing);
    ok(&o);
    assert!(stdout(&o).contains("nothing to clean"), "{}", stdout(&o));
}

fn doctor(gen_path: &Path, json_out: bool, cache_dir: &Path) -> Output {
    let mut cmd = bare(&["doctor"]);
    if json_out {
        cmd.arg("--json");
    }
    cmd.arg("--cache-dir")
        .arg(cache_dir)
        .env("WARPSPEC_GEN", gen_path)
        .output()
        .expect("run warpspec doctor")
}

#[test]
fn doctor_reports_a_ready_machine() {
    let t = populated();
    let o = doctor(generator(), true, t.path());
    ok(&o);
    let v = json(&o);
    assert_eq!(v["ok"], true);
    assert_eq!(v["warpspec"]["version"], env!("CARGO_PKG_VERSION"));
    assert!(v["warpspec"]["path"].is_string());
    assert_eq!(v["generator"]["ok"], true);
    assert_eq!(v["generator"]["path"], generator().to_str().unwrap());
    assert_eq!(v["generator"]["version"], env!("CARGO_PKG_VERSION"));
    assert!(v["cpu"]["cores"].as_u64().unwrap() >= 1);
    assert_eq!(v["cpu"]["cranelift"]["ok"], true);
    assert!(v["cpu"]["cranelift"]["target"].is_string());
    assert_eq!(v["cache"]["path"], t.path().to_str().unwrap());
    assert_eq!(v["cache"]["writable"], true);
    assert_eq!(v["cache"]["bytes"], POPULATED_BYTES);
    for key in ["ok", "backend", "device", "error"] {
        assert!(v["gpu"].get(key).is_some(), "gpu.{key} missing: {v}");
    }
    assert!(v["rust"]["note"].is_string());
    assert!(v["hints"].is_array());
    // the Metal probe on Apple silicon finds the GPU
    if cfg!(all(target_os = "macos", target_arch = "aarch64")) {
        assert_eq!(v["gpu"]["backend"], "metal", "{v}");
        assert_eq!(v["gpu"]["ok"], true, "{v}");
        assert!(
            v["gpu"]["device"].as_str().unwrap().starts_with("Apple"),
            "{v}"
        );
    }

    let o = doctor(generator(), false, t.path());
    ok(&o);
    let text = stdout(&o);
    assert!(text.contains("tla-gpu-gen"), "{text}");
    assert!(text.contains("Cranelift JIT"), "{text}");
    assert!(text.contains("ready: "), "{text}");
}

#[test]
fn doctor_fails_without_a_generator() {
    let t = tempfile::tempdir().unwrap();
    let missing = t.path().join("no-such-tla-gpu-gen");
    let o = doctor(&missing, true, t.path());
    assert_eq!(o.status.code(), Some(1), "{}", stdout(&o));
    let v = json(&o);
    assert_eq!(v["ok"], false);
    assert_eq!(v["generator"]["ok"], false);
    assert!(
        v["generator"]["error"]
            .as_str()
            .unwrap()
            .contains("WARPSPEC_GEN"),
        "{v}"
    );
    // the CPU and the cache still check out
    assert_eq!(v["cache"]["writable"], true);

    let o = doctor(&missing, false, t.path());
    assert_eq!(o.status.code(), Some(1));
    let text = stdout(&o);
    assert!(text.contains("FAIL"), "{text}");
    assert!(text.contains("not ready"), "{text}");
}
