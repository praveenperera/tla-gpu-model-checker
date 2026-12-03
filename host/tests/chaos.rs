//! Chaos sizing on the CPU: every generated model below runs at 1, 4 and many threads under
//! hostile capacities (a fingerprint table at 97% load, a compact set of
//! 16 buckets that spills into runs many times a level, a 64-slot level table, and host
//! budgets of 0, 1 MiB and 4 MiB that send runs and frontier chunks to files). A thread count
//! or a sizing must never change a count, a verdict or the depth of a counterexample, and a
//! capacity that is too small must stop the run with the same clean error every time
//!
//! `cargo xtask verify stress` reruns this file with `WARPSPEC_STRESS_DEEP=1` (larger models
//! and every spill budget on each), `WARPSPEC_STRESS_REPS` (repeats of every run) and
//! `WARPSPEC_STRESS_THREADS` (a comma-separated thread list)

use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};

use serde_json::Value;

/// distinct, generated and depth of a completed search
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Counts {
    distinct: u64,
    generated: u64,
    depth: u64,
}

const fn counts(distinct: u64, generated: u64, depth: u64) -> Counts {
    Counts {
        distinct,
        generated,
        depth,
    }
}

/// How a run ended, parsed once from the host's stdout and stderr
#[derive(Clone, Debug, PartialEq, Eq)]
enum Outcome {
    Pass(Counts),
    /// An invariant failed; `trace` holds each state's variables, the initial state first
    Invariant {
        name: String,
        trace: Vec<Value>,
    },
    Deadlock {
        trace: Vec<Value>,
    },
    /// A capacity ran out: the checker error up to its first detail (`table full`,
    /// `compact set full`), since the detail names states the threads happened to race for
    Full(String),
}

impl Outcome {
    fn parse(ok: bool, stdout: &str, stderr: &str) -> Result<Self, String> {
        let last = stdout
            .lines()
            .rev()
            .find_map(|l| serde_json::from_str::<Value>(l).ok());
        if ok {
            let v = last.ok_or_else(|| format!("a pass printed no JSON: {stdout}"))?;
            let n = |k: &str| v[k].as_u64().ok_or_else(|| format!("no {k} in {v}"));
            return Ok(Self::Pass(counts(
                n("distinct")?,
                n("generated_all")?,
                n("depth")?,
            )));
        }

        let err = stderr
            .split("checker error: ")
            .nth(1)
            .map(|rest| {
                rest.split(['\x1b', '\n'])
                    .next()
                    .unwrap_or(rest)
                    .trim()
                    .to_string()
            })
            .ok_or_else(|| format!("the run failed without a checker error:\n{stderr}"))?;
        let trace = || -> Result<Vec<Value>, String> {
            let v = last
                .clone()
                .ok_or_else(|| format!("{err}: no trace on stdout"))?;
            let steps = v["trace"]
                .as_array()
                .ok_or_else(|| format!("{err}: no trace in {v}"))?;
            Ok(steps.iter().map(|s| s["vars"].clone()).collect())
        };
        if let Some(name) = err.strip_prefix("invariant violated: ") {
            return Ok(Self::Invariant {
                name: name.to_string(),
                trace: trace()?,
            });
        }
        if err == "deadlock" {
            return Ok(Self::Deadlock { trace: trace()? });
        }
        if err.starts_with("table full") || err.starts_with("compact set full") {
            let kind = err.split(" at depth").next().unwrap_or(&err);
            return Ok(Self::Full(kind.to_string()));
        }

        Err(format!("unexpected checker error {err:?}"))
    }

    /// What every run of a model must agree on: the counts, or the verdict and the
    /// shortest counterexample's length (traces of the same length may pass through
    /// different states)
    fn class(&self) -> String {
        match self {
            Self::Pass(c) => format!("pass {}/{}/{}", c.distinct, c.generated, c.depth),
            Self::Invariant { name, trace } => format!("invariant {name} at {}", trace.len()),
            Self::Deadlock { trace } => format!("deadlock at {}", trace.len()),
            Self::Full(kind) => kind.clone(),
        }
    }
}

/// The capacities a run gets
#[derive(Clone, Copy, Debug)]
enum Sizing {
    /// The default 2^27-slot table
    Roomy,
    /// A fingerprint table of this many slots
    Slots(u64),
    /// A compact set of this many buckets and no spill tier
    Compact(u64),
    /// A compact set of 16 buckets and a 64-slot level table, spilling to host memory of
    /// this budget and then to files
    Spill(&'static str),
}

impl Sizing {
    fn args(self, dir: &str) -> Vec<String> {
        let s = |a: &[&str]| a.iter().map(|x| x.to_string()).collect();
        match self {
            Self::Roomy => vec![],
            Self::Slots(n) => s(&["--slots", &n.to_string()]),
            Self::Compact(nb) => s(&["--compact", &nb.to_string()]),
            Self::Spill(ram) => s(&[
                "--compact",
                "16",
                "--slots",
                "64",
                "--spill",
                dir,
                "--spill-ram",
                ram,
            ]),
        }
    }
}

/// The matrix's knobs, from the environment `cargo xtask verify stress` sets
struct Stress {
    deep: bool,
    reps: usize,
    threads: Vec<usize>,
}

fn stress() -> Stress {
    let cpus = std::thread::available_parallelism().map_or(8, |n| n.get());
    let threads = match std::env::var("WARPSPEC_STRESS_THREADS") {
        Ok(list) => list
            .split(',')
            .map(|t| {
                t.trim()
                    .parse()
                    .expect("WARPSPEC_STRESS_THREADS takes numbers")
            })
            .collect(),
        Err(_) => vec![1, 4, cpus.max(8)],
    };
    Stress {
        deep: std::env::var_os("WARPSPEC_STRESS_DEEP").is_some_and(|v| v == "1"),
        reps: std::env::var("WARPSPEC_STRESS_REPS").map_or(1, |r| {
            r.parse().expect("WARPSPEC_STRESS_REPS takes a number")
        }),
        threads,
    }
}

/// A fresh spill directory, so runs in parallel tests never share one
fn spill_dir() -> PathBuf {
    static NEXT: AtomicUsize = AtomicUsize::new(0);
    let d = PathBuf::from(env!("CARGO_TARGET_TMPDIR"))
        .join("chaos")
        .join(format!(
            "{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
    std::fs::create_dir_all(&d).unwrap();
    d
}

/// `gen-cpu-bfs` of `model` at `threads` threads under `sizing`, with a trace on failure
fn run(model: &str, threads: usize, sizing: Sizing) -> Outcome {
    let dir = spill_dir();
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_tla-gpu-host"));
    cmd.args([
        "gen-cpu-bfs",
        "--model",
        model,
        "--threads",
        &threads.to_string(),
        "--skip-liveness",
    ])
    .args(sizing.args(dir.to_str().unwrap()));
    let out = cmd.output().expect("run tla-gpu-host");
    let (stdout, stderr) = (
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
    let outcome = Outcome::parse(out.status.success(), &stdout, &stderr)
        .unwrap_or_else(|e| panic!("{model} {threads} threads {sizing:?}: {e}"));

    // a run's spill files go when it ends, whatever stopped it
    let left = std::fs::read_dir(&dir).unwrap().count();
    assert_eq!(
        left,
        0,
        "{model} {threads} threads {sizing:?}: {left} files left in {}",
        dir.display()
    );
    std::fs::remove_dir(&dir).unwrap();
    outcome
}

/// Runs `model` under every thread count, sizing and repeat; every outcome's class must be
/// `want`'s, and each counterexample must pass `valid`
fn agree(model: &str, sizings: &[Sizing], want: &str, valid: fn(&Outcome) -> Result<(), String>) {
    let s = stress();
    for &sizing in sizings {
        for &threads in &s.threads {
            for rep in 0..s.reps {
                let got = run(model, threads, sizing);
                assert_eq!(
                    got.class(),
                    want,
                    "{model} {threads} threads {sizing:?} rep {rep}"
                );
                if let Err(e) = valid(&got) {
                    panic!(
                        "{model} {threads} threads {sizing:?} rep {rep}: invalid counterexample: {e}\n{got:?}"
                    );
                }
            }
        }
    }
}

fn no_check(_: &Outcome) -> Result<(), String> {
    Ok(())
}

/// The sizings a passing model of `distinct` states must come through unchanged
fn sizings(distinct: u64, spill: bool, deep: bool) -> Vec<Sizing> {
    // 97% load: a probe sequence still ends well inside the table's probe limit; and a
    // compact set of 7 states a bucket at about 70% load
    let mut v = vec![
        Sizing::Roomy,
        Sizing::Slots(distinct + distinct / 32),
        Sizing::Compact((distinct / 5).max(16)),
    ];
    if spill {
        v.push(Sizing::Spill("0"));
        v.push(Sizing::Spill("1M"));
        if deep {
            v.push(Sizing::Spill("4M"));
        }
    }
    v
}

/// `model` keeps `want` under every sizing (the spill tier's only with `spill`, as tiny
/// compact sets spill slowly at many threads)
fn keeps_counts(model: &str, want: Counts, spill: bool) {
    let deep = stress().deep;
    agree(
        model,
        &sizings(want.distinct, spill || deep, deep),
        &Outcome::Pass(want).class(),
        no_check,
    );
}

// TLC v1.8.0's counts: results/tlc/examples/paxos_mcvoting-w1.log, ewd998big-n2-w8.log,
// lm-c6-w24.log and ewd998-n3-w8.log; german_cmp and pc_r2 hold the counts the CPU and GPU
// gencheck gates hold them to

#[test]
fn voting_keeps_its_counts_under_every_sizing() {
    keeps_counts("voting", counts(77, 451, 11), true);
}

#[test]
fn german_cmp_keeps_its_counts_under_every_sizing() {
    keeps_counts("german_cmp", counts(1107, 3281, 19), true);
}

#[test]
fn ewd998big_n2_keeps_its_counts_under_every_sizing() {
    keeps_counts("ewd998big_n2", counts(16_354, 83_308, 35), true);
}

#[test]
fn lm_c6_keeps_its_counts_under_every_sizing() {
    keeps_counts("lm_c6", counts(724_274, 2_729_079, 61), false);
}

#[test]
fn larger_models_keep_their_counts_under_every_sizing_when_deep() {
    if !stress().deep {
        return;
    }
    keeps_counts("ewd998_n3", counts(1_520_618, 11_238_019, 59), true);
    keeps_counts("pc_r2", counts(1_321_761, 16_959_159, 28), true);
}

#[test]
fn a_table_at_full_load_passes_or_stops_cleanly() {
    // at 100% load a key may probe past the limit, and how far each key probes depends on the
    // order the threads insert in, so either ending is right; a wrong count never is
    let s = stress();
    for (model, want) in [
        ("ewd998big_n2", counts(16_354, 83_308, 35)),
        ("lm_c6", counts(724_274, 2_729_079, 61)),
    ] {
        for &threads in &s.threads {
            for rep in 0..s.reps {
                let got = run(model, threads, Sizing::Slots(want.distinct));
                assert!(
                    matches!(&got, Outcome::Pass(c) if *c == want)
                        || got == Outcome::Full("table full".into()),
                    "{model} {threads} threads rep {rep}: {got:?}"
                );
            }
        }
    }
}

#[test]
fn too_small_capacities_stop_cleanly_at_every_thread_count() {
    // one slot short of the state count, and a compact set of 16 buckets with no spill tier
    agree(
        "ewd998big_n2",
        &[Sizing::Slots(16_353)],
        "table full",
        no_check,
    );
    agree("lm_c6", &[Sizing::Slots(724_273)], "table full", no_check);
    agree(
        "lm_c6",
        &[Sizing::Compact(16)],
        "compact set full",
        no_check,
    );
}

/// DieHard's actions, so its counterexample can be replayed step by step
fn diehard_next(big: i64, small: i64) -> Vec<(i64, i64)> {
    let pour_small = small.min(5 - big);
    let pour_big = big.min(3 - small);
    vec![
        (big, 3),
        (5, small),
        (big, 0),
        (0, small),
        (big + pour_small, small - pour_small),
        (big - pour_big, small + pour_big),
    ]
}

fn trace_of(o: &Outcome) -> Result<&[Value], String> {
    match o {
        Outcome::Invariant { trace, .. } | Outcome::Deadlock { trace } => Ok(trace),
        other => Err(format!("no counterexample in {other:?}")),
    }
}

fn diehard_valid(o: &Outcome) -> Result<(), String> {
    let jugs = |s: &Value| {
        (
            s["big"].as_i64().unwrap_or(-1),
            s["small"].as_i64().unwrap_or(-1),
        )
    };
    let trace = trace_of(o)?;
    if jugs(&trace[0]) != (0, 0) {
        return Err(format!("starts at {:?}", trace[0]));
    }
    for w in trace.windows(2) {
        let (from, to) = (jugs(&w[0]), jugs(&w[1]));
        if !diehard_next(from.0, from.1).contains(&to) {
            return Err(format!("{from:?} -> {to:?} is no DieHard step"));
        }
    }
    let last = jugs(trace.last().unwrap());
    if last.0 != 4 {
        return Err(format!("ends at {last:?}, which satisfies NotSolved"));
    }
    Ok(())
}

fn last_state(o: &Outcome, check: impl Fn(&Value) -> bool) -> Result<(), String> {
    let last = trace_of(o)?.last().ok_or("an empty trace")?;
    if check(last) {
        Ok(())
    } else {
        Err(format!(
            "the last state {last} does not violate the property"
        ))
    }
}

#[test]
fn violations_stop_at_the_same_depth_with_a_valid_trace() {
    let s = &[
        Sizing::Roomy,
        Sizing::Compact(1 << 12),
        Sizing::Spill("0"),
        Sizing::Spill("1M"),
    ];
    // the shortest counterexamples, as in results/gen/trace-check.tsv, which compares each
    // trace with single-worker TLC's
    agree(
        "trace_diehard",
        s,
        "invariant NotSolved at 7",
        diehard_valid,
    );
    agree("trace_mcdieharder", s, "invariant NotSolved at 7", |o| {
        last_state(o, |v| v["contents"]["j1"] == 4 || v["contents"]["j2"] == 4)
    });
    agree("trace_hanoi", s, "invariant NotSolved at 32", |o| {
        last_state(o, |v| v["towers"] == serde_json::json!([0, 0, 31]))
    });
    agree("trace_missionaries", s, "invariant Solution at 12", |o| {
        last_state(o, |v| {
            v["who_is_on_bank"]["E"]
                .as_array()
                .is_some_and(Vec::is_empty)
        })
    });
    agree("trace_twoinv", s, "invariant A at 2", no_check);
    // both processes hold one lock and wait on the other's
    agree("trace_deadlock", s, "deadlock at 3", |o| {
        last_state(o, |v| {
            v["pc"]["P"] == 1 && v["pc"]["Q"] == 1 && v["owner"]["a"] != v["owner"]["b"]
        })
    });
}
