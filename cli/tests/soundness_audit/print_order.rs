//! A model that prints but writes no TLC register checks each successor's invariants in the
//! order TLC does, even where the default table fills and grows in the middle of a state's
//! successors, so PrintT output and the first violation match TLC's one worker

use std::path::Path;
use std::process::{Command, Output};

use serde_json::Value;

use crate::harness::{counts, generator, json, run, stdout};
use crate::support::{BACKENDS, arg, write_spec};

/// 2000 initial states fanning to 8000 more, far past the 4096 slots the default table
/// starts with
fn spec(name: &str, fan: &str, inv: &str) -> String {
    format!(
        "---- MODULE {name} ----
EXTENDS Naturals, TLC
VARIABLES x, y
TypeOK == x \\in 1..2000 /\\ y \\in 0..4
Init == x \\in 1..2000 /\\ y = 0
Fan == y = 0 /\\ PrintT(<<\"fan\", x>>){fan} /\\ y' \\in 1..4 /\\ UNCHANGED x
Stay == y # 0 /\\ UNCHANGED <<x, y>>
Next == Fan \\/ Stay
Inv == PrintT(<<\"inv\", x, y>>){inv}
====
"
    )
}

const CFG: &str = "INIT Init\nNEXT Next\nINVARIANTS TypeOK Inv\n";

/// TLC's prints on one worker: each initial state's invariant, then for each initial state
/// its Fan print followed by the invariants of its four successors
fn tlc_prints() -> Vec<String> {
    let mut out: Vec<String> = (1..=2000).map(|x| format!("<<\"inv\", {x}, 0>>")).collect();
    for x in 1..=2000 {
        out.push(format!("<<\"fan\", {x}>>"));
        out.extend((1..=4).map(|y| format!("<<\"inv\", {x}, {y}>>")));
    }
    out
}

/// The exit code and report of checking `tla` on one worker on `backend` with `extra` flags
fn check(dir: &Path, name: &str, tla: &str, backend: &str, extra: &[&str]) -> (Option<i32>, Value) {
    let (spec, conf) = write_spec(dir, name, tla, CFG);
    let mut args = vec![
        "check",
        arg(&spec),
        arg(&conf),
        "--cpu",
        "--cpu-backend",
        backend,
        "--threads",
        "1",
        "--json",
    ];
    args.extend_from_slice(extra);
    let out = run(&args);
    (out.status.code(), json(&out))
}

fn prints(v: &Value) -> Vec<String> {
    v["prints"]
        .as_array()
        .unwrap_or_else(|| panic!("prints: {v}"))
        .iter()
        .map(|p| p.as_str().expect("a print").to_string())
        .collect()
}

/// TLC (2026.11.28, `-workers 1`): 10000 distinct states, 18000 generated, depth 2, and the
/// 12000 prints of `tlc_prints`, under the default growing table and a fixed one alike
#[test]
fn prints_keep_tlc_order_while_the_table_grows() {
    let dir = tempfile::tempdir().expect("temp dir");
    let tla = spec("PrintLevel", "", "");
    let want = tlc_prints();
    for b in BACKENDS {
        for extra in [&[][..], &["--slots", "1048576"][..]] {
            let (code, v) = check(dir.path(), "PrintLevel", &tla, b, extra);
            assert_eq!(code, Some(0), "{b} {extra:?}: {v}");
            assert_eq!(counts(&v), (10000, 18000, 2), "{b} {extra:?}: {v}");
            let got = prints(&v);
            let first = got.iter().zip(&want).position(|(g, w)| g != w);
            assert_eq!(
                (got.len(), first),
                (want.len(), None),
                "{b} {extra:?}: first difference at {first:?}"
            );
        }
    }
}

/// TLC stops at the state x = 499, y = 3 with exit 12, having printed everything up to that
/// state's invariant and nothing of a later state: the Assert on x = 600 never runs. TLC
/// prints Fan of x = 499 twice more while it rebuilds the trace, which warpspec leaves out
#[test]
fn a_violation_mid_growth_prints_nothing_after_it() {
    let dir = tempfile::tempdir().expect("temp dir");
    let tla = spec(
        "PrintLevelStop",
        " /\\ Assert(x # 600, \"late error\")",
        " /\\ (x # 499 \\/ y # 3)",
    );
    let all = tlc_prints();
    let end = all
        .iter()
        .position(|p| p == "<<\"inv\", 499, 3>>")
        .expect("the violating state's print");
    let want = &all[..=end];
    for b in BACKENDS {
        for extra in [&[][..], &["--slots", "1048576"][..]] {
            let (code, v) = check(dir.path(), "PrintLevelStop", &tla, b, extra);
            assert_eq!(code, Some(12), "{b} {extra:?}: {v}");
            assert_eq!(v["violation"]["property"], "Inv", "{b} {extra:?}: {v}");
            let trace: Vec<&Value> = v["trace"]
                .as_array()
                .unwrap_or_else(|| panic!("a trace: {v}"))
                .iter()
                .map(|s| &s["vars"])
                .collect();
            assert_eq!(trace.len(), 2, "{b} {extra:?}: {v}");
            assert_eq!(trace[1]["x"], 499, "{b} {extra:?}: {v}");
            assert_eq!(trace[1]["y"], 3, "{b} {extra:?}: {v}");
            let got = prints(&v);
            let first = got.iter().zip(want).position(|(g, w)| g != w);
            assert_eq!(
                (got.len(), first),
                (want.len(), None),
                "{b} {extra:?}: first difference at {first:?}"
            );
        }
    }
}

/// Runs `gen-cpu-bfs` directly on the built runner for `backend` (`jit` via `warpspec __runner`,
/// `rustc` via the cached runner binary) so tests can pass `--auto-ram` and `--auto-spill-dir`
fn run_bfs_direct(
    dir: &Path,
    name: &str,
    tla: &str,
    cfg: &str,
    backend: &str,
    extra: &[&str],
) -> Output {
    let (spec, conf) = write_spec(dir, name, tla, cfg);
    match backend {
        "jit" => {
            let rs = dir.join(format!("{name}.rs"));
            let lir = dir.join(format!("{name}.lir"));
            let desc = dir.join(format!("{name}.json"));
            let gen_out = Command::new(generator())
                .args([
                    "--no-effects",
                    "--emit-lir",
                    arg(&lir),
                    arg(&spec),
                    arg(&conf),
                    arg(&rs),
                ])
                .output()
                .expect("run tla-gpu-gen");
            assert!(
                gen_out.status.success(),
                "tla-gpu-gen failed for {name}: {}",
                String::from_utf8_lossy(&gen_out.stderr)
            );
            Command::new(env!("CARGO_BIN_EXE_warpspec"))
                .args([
                    "__runner",
                    "--model",
                    arg(&rs),
                    "--description",
                    arg(&desc),
                    "--",
                    "gen-cpu-bfs",
                    "--installed",
                    "--no-trace",
                ])
                .args(extra)
                .output()
                .expect("run warpspec __runner")
        }
        "rustc" => {
            let built = run(&[
                "check",
                arg(&spec),
                arg(&conf),
                "--cpu",
                "--cpu-backend",
                "rustc",
                "--build-only",
                "--json",
            ]);
            let v = json(&built);
            assert_eq!(built.status.code(), Some(0), "{name} rustc build: {v}");
            let runner = Path::new(v["cache"]["dir"].as_str().expect("cache dir")).join("runner");
            Command::new(runner)
                .args([
                    "gen-cpu-bfs",
                    "--model",
                    "user_spec",
                    "--skip-liveness",
                    "--no-trace",
                ])
                .args(extra)
                .output()
                .expect("run rustc runner")
        }
        other => panic!("unexpected backend {other}"),
    }
}

/// An auto-sized run that must keep TLC's candidate order — a printing model on one worker,
/// or a model that writes TLC's registers with TLCSet — stops with a capacity error when the
/// table outgrows `--auto-ram` instead of falling back to the compact set and spill tier,
/// which check a chunk's successors after expanding its states and could flip the first
/// violation (`Late` at x = 600, y = 1 instead of TLC's `Inv` at x = 499, y = 3). A printing
/// model on two workers, where TLC's own order is unfixed, still spills and finishes cleanly
#[test]
fn an_ordered_run_stops_at_the_memory_budget_instead_of_spilling() {
    let dir = tempfile::tempdir().expect("temp dir");
    let spill = dir.path().join("spill");

    // SpillWrong: Late precedes Inv in cfg; TLC (-workers 1) hits Inv at x = 499, y = 3,
    // while spilling out of order would hit Late at x = 600, y = 1
    let spill_wrong_tla = "---- MODULE SpillWrong ----
EXTENDS Naturals, TLC
VARIABLES x, y
TypeOK == x \\in 1..2000 /\\ y \\in 0..4
Init == x \\in 1..2000 /\\ y = 0
Fan == y = 0 /\\ PrintT(<<\"fan\", x>>) /\\ y' \\in 1..4 /\\ UNCHANGED x
Stay == y # 0 /\\ UNCHANGED <<x, y>>
Next == Fan \\/ Stay
Late == (x # 600 \\/ y # 1)
Inv == PrintT(<<\"inv\", x, y>>) /\\ (x # 499 \\/ y # 3)
====
";
    let spill_wrong_cfg = "INIT Init\nNEXT Next\nINVARIANTS TypeOK Late Inv\n";

    // RegisterFanBudget: writes TLCSet(0, x) and fans 1,024 successors past a tiny 2 KiB budget
    let reg_tla = "---- MODULE RegisterFanBudget ----
EXTENDS Naturals, TLC
VARIABLE x
TypeOK == x \\in 0..1024
Init == x = 0 /\\ TLCSet(0, 0)
Fan == x = 0 /\\ TLCSet(0, x) /\\ x' \\in 1..1024
Stay == x > 0 /\\ UNCHANGED x
Next == Fan \\/ Stay
====
";
    let reg_cfg = "INIT Init\nNEXT Next\nINVARIANT TypeOK\nCHECK_DEADLOCK FALSE\n";

    let print_level_tla = spec("PrintLevelBudget", "", "");

    for b in BACKENDS {
        // 1. Single-worker printing model stops with a capacity error at 96 KiB
        let _ = std::fs::remove_dir_all(&spill);
        std::fs::create_dir_all(&spill).expect("spill dir");
        let out = run_bfs_direct(
            dir.path(),
            "SpillWrong",
            spill_wrong_tla,
            spill_wrong_cfg,
            b,
            &[
                "--threads",
                "1",
                "--auto-ram",
                "98304",
                "--auto-spill-dir",
                arg(&spill),
            ],
        );
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            !out.status.success(),
            "SpillWrong {b}: expected capacity stop:\nstdout: {}\nstderr: {stderr}",
            stdout(&out)
        );
        assert!(
            stderr.contains("checker error:")
                && stderr.contains("memory budget")
                && stderr.contains("Print or PrintT on one worker")
                && stderr.contains("so the search stops here"),
            "SpillWrong {b}: {stderr}"
        );
        assert!(
            !stderr.contains("moving to the compact set and spilling")
                && !stderr.contains("Invariant Late"),
            "SpillWrong {b}: must not spill or report Late:\n{stderr}"
        );
        assert_eq!(
            std::fs::read_dir(&spill).expect("spill dir").count(),
            0,
            "SpillWrong {b}: spill dir must stay empty"
        );

        // 2. Register-writing model (TLCSet) also stops with a capacity error at 2 KiB even
        //    when asked for 2 threads (rt_begin pins it to 1 worker)
        let _ = std::fs::remove_dir_all(&spill);
        std::fs::create_dir_all(&spill).expect("spill dir");
        let out = run_bfs_direct(
            dir.path(),
            "RegisterFanBudget",
            reg_tla,
            reg_cfg,
            b,
            &[
                "--threads",
                "2",
                "--auto-start",
                "16",
                "--auto-ram",
                "2048",
                "--auto-spill-dir",
                arg(&spill),
            ],
        );
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            !out.status.success(),
            "RegisterFanBudget {b}: expected capacity stop:\n{stderr}"
        );
        assert!(
            stderr.contains("checker error:")
                && stderr.contains("memory budget")
                && stderr.contains("TLCSet")
                && stderr.contains("so the search stops here"),
            "RegisterFanBudget {b}: {stderr}"
        );
        assert!(
            !stderr.contains("moving to the compact set and spilling"),
            "RegisterFanBudget {b}: must not spill:\n{stderr}"
        );
        assert_eq!(
            std::fs::read_dir(&spill).expect("spill dir").count(),
            0,
            "RegisterFanBudget {b}: spill dir must stay empty"
        );

        // 3. Same 96 KiB budget on a printing model with 2 workers DOES spill and completes
        //    with TLC's exact counts (confirming the budget genuinely triggers spill)
        let _ = std::fs::remove_dir_all(&spill);
        std::fs::create_dir_all(&spill).expect("spill dir");
        let out = run_bfs_direct(
            dir.path(),
            "PrintLevelBudget",
            &print_level_tla,
            CFG,
            b,
            &[
                "--threads",
                "2",
                "--auto-ram",
                "98304",
                "--auto-spill-dir",
                arg(&spill),
            ],
        );
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(out.status.success(), "PrintLevelBudget {b}: {stderr}");
        assert!(
            stderr.contains("moving to the compact set and spilling"),
            "PrintLevelBudget {b}: expected spill under 96 KiB:\n{stderr}"
        );
        let summary: Value = stdout(&out)
            .lines()
            .last()
            .and_then(|l| serde_json::from_str(l).ok())
            .unwrap_or_else(|| panic!("summary JSON for {b}: {}", stdout(&out)));
        assert_eq!(
            (
                summary["distinct"].as_u64(),
                summary["generated_all"].as_u64(),
                summary["depth"].as_u64()
            ),
            (Some(10000), Some(18000), Some(2)),
            "PrintLevelBudget {b}: {summary}"
        );
    }
}

/// An invariant that prints or writes TLC's registers on an initial state the CONSTRAINT
/// prunes (or on a kept initial state after a failing pruned one) cannot match both TLC's
/// stopping run (which stops at First and prints only `<<"later", 0>>`) and `-continue`
/// (which prints `0, 1, 2` in Init's order), so the generator refuses it instead of printing
/// out of order
#[test]
fn a_pruned_initial_state_with_invariant_effects_is_refused() {
    let dir = tempfile::tempdir().expect("temp dir");
    let cases = [
        // PrunedPrint: x = 1 pruned, fails First, Later prints on pruned x = 1
        (
            "PrunedPrint",
            "First == x # 1\nLater == PrintT(<<\"later\", x>>)\n",
            "invariant Later runs TLC's TLCSet, Print or PrintT on an initial state the CONSTRAINT prunes",
        ),
        // Passing pruned state whose invariant still prints out of Init's order
        (
            "PrunedPrintPass",
            "First == TRUE\nLater == PrintT(<<\"later\", x>>)\n",
            "invariant Later runs TLC's TLCSet, Print or PrintT on an initial state the CONSTRAINT prunes",
        ),
        // Pruned x = 1 fails without printing, while kept x = 2 after it prints in Later
        (
            "KeptPrintAfterPrunedFail",
            "First == x # 1\nLater == x = 1 \\/ PrintT(<<\"later\", x>>)\n",
            "invariant Later runs TLC's TLCSet, Print or PrintT on a later initial state after an initial state the CONSTRAINT prunes failed",
        ),
    ];

    let cfg =
        "INIT Init\nNEXT Next\nCONSTRAINT Small\nINVARIANTS First Later\nCHECK_DEADLOCK FALSE\n";
    for (name, invs, why) in cases {
        let tla = format!(
            "---- MODULE {name} ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x \\in 0..2
Next == UNCHANGED x
Small == x # 1
{invs}====
"
        );
        let (spec, conf) = write_spec(dir.path(), name, &tla, cfg);
        for b in BACKENDS {
            for extra in [&[][..], &["--continue"][..]] {
                let mut args = vec![
                    "check",
                    arg(&spec),
                    arg(&conf),
                    "--cpu",
                    "--cpu-backend",
                    b,
                    "--threads",
                    "1",
                    "--json",
                ];
                args.extend_from_slice(extra);
                let out = run(&args);
                let v = json(&out);
                assert_eq!(out.status.code(), Some(1), "{name} {b} {extra:?}: {v}");
                assert_eq!(v["result"], "stopped", "{name} {b} {extra:?}: {v}");
                assert_eq!(
                    v["error"]["kind"], "generation",
                    "{name} {b} {extra:?}: {v}"
                );
                let msg = v["error"]["message"].as_str().expect("error message");
                assert!(msg.contains(why), "{name} {b} {extra:?}: {v}");
            }
        }
    }
}
