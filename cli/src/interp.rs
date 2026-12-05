//! Tier 0: checking a spec in process with the `warpspec-interp` interpreter, with no
//! generator and no compiler
//!
//! A cold check (no cached generation for its inputs, or `--no-cache`) on the CPU or the
//! default backend runs the interpreter first, up to a limit on distinct states and time;
//! past it, or on a spec the interpreter does not evaluate, the check goes on to the compiled
//! pipeline as before. `--cpu-backend interp` runs only the interpreter, with no limit. When
//! the generator refuses a spec for its shape, or its search overflows the encoding and no
//! wider layout settles it, the interpreter checks it with no limit, and the refusal or
//! overflow stands only when the interpreter cannot check it either
//!
//! The interpreter reports what the compiled pipeline would: a pass, a violated invariant or
//! a deadlock, with the same counts and trace. A cold check hands an evaluation error to the
//! compiled pipeline, whose reporting of it is TLC's; a check nothing else can run reports it
//! from the interpreter

use std::time::{Duration, Instant};

use serde::Serialize;
use serde_json::Value;

use crate::backend::BackendChoice;
use crate::cache::Cache;
use crate::check::{CheckOptions, Inputs};
use crate::cpu_backend::{CpuBackend, CpuBackendChoice};
use crate::generator::{self, AfterCheck, Ints, Lowering};
use crate::outcome::{
    BfsTotals, EvalError, InitTotals, Raised, SearchStats, Stats, Stop, StopKind, StoppedBfs,
    Verdict,
};
use crate::report::Draft;
use crate::runtime;

/// The variable that turns tier 0 off (`off`, `0` or `false`), cold checks and the fallback
/// after a refusal alike
pub const ENV: &str = "WARPSPEC_TIER0";
/// The most distinct states a cold check keeps before it hands the spec to the compiled
/// pipeline
pub const ENV_MAX_STATES: &str = "WARPSPEC_TIER0_MAX_STATES";
/// The most milliseconds a cold check searches before it hands the spec on
pub const ENV_MAX_MS: &str = "WARPSPEC_TIER0_MAX_MS";

/// The cold check's default limits. A cold compiled check spends 50 to 270 ms generating and
/// compiling before it searches, about what the interpreter takes to generate 30,000 states,
/// so past about that time the compile pays for itself, and promoting then costs at most
/// twice the better of the two. The interpreter holds about 1 KB a distinct state, so the
/// state limit keeps it near 50 MB where the time limit has not yet stopped it
const MAX_STATES: u64 = 50_000;
const MAX_MS: u64 = 100;

/// What tier 0 did in a check, for the report
#[derive(Clone, Debug, PartialEq, Serialize)]
pub struct Tier0 {
    /// What became of the check
    pub outcome: Outcome,
    /// Why it was not `checked`
    #[serde(skip_serializing_if = "Option::is_none")]
    pub reason: Option<String>,
    /// Loading and searching, in seconds
    pub seconds: f64,
    /// The evaluation error, one TLC raises too, that a cold check met and handed to the
    /// compiled pipeline to report in TLC's words, which that pipeline must then report as
    /// an error too
    #[serde(skip)]
    pub handed_error: Option<String>,
}

/// What became of a check tier 0 took part in, as the report's `tier0.outcome` names it
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "lowercase")]
pub enum Outcome {
    /// The interpreter gave the verdict
    Checked,
    /// It passed its limit and the compiled pipeline took over
    Promoted,
    /// It does not evaluate the spec, or met an error the compiled pipeline reports
    Declined,
    /// The generator refused the spec and the interpreter checked it
    Fallback,
    /// Neither could check it
    Refused,
}

impl std::fmt::Display for Outcome {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(match self {
            Self::Checked => "checked",
            Self::Promoted => "promoted",
            Self::Declined => "declined",
            Self::Fallback => "fallback",
            Self::Refused => "refused",
        })
    }
}

/// How a check uses the interpreter
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Use {
    /// A cold check: up to the limits, then the compiled pipeline
    Cold,
    /// `--cpu-backend interp`: the interpreter alone
    Only,
    /// The generator refused the spec
    Fallback,
}

/// Whether tier 0 is turned off by `WARPSPEC_TIER0`
fn disabled() -> bool {
    std::env::var(ENV).is_ok_and(|v| {
        matches!(
            v.trim().to_ascii_lowercase().as_str(),
            "off" | "0" | "false" | "no"
        )
    })
}

/// Why the interpreter cannot run a check with these options, if it cannot
fn unfit(opts: &CheckOptions) -> Option<&'static str> {
    Some(if opts.simulate.is_some() {
        "--simulate"
    } else if opts.dfid.is_some() {
        "--dfid"
    } else if opts.continue_search {
        "--continue"
    } else if opts.checkpoint.is_some() {
        "--checkpoint and --recover"
    } else if opts.diagnostics.any() {
        "--coverage and --dump-dot"
    } else if opts.build_only {
        "--build-only"
    } else if opts.generator.all_init {
        "--all-init"
    } else if opts.compact.is_some() {
        // tier 0 keeps every state it finds in memory, so it would pass a search the compact
        // set's capacity stops, and could not refuse its bounds as the compiled tier does
        "--compact"
    } else if opts.spill.is_some() {
        // nor does it spill anything to disk
        "--spill"
    } else {
        return None;
    })
}

/// A number from the variable `name`, else `default`
fn limit_var(name: &str, default: u64) -> u64 {
    std::env::var(name)
        .ok()
        .and_then(|v| v.trim().parse().ok())
        .unwrap_or(default)
}

/// Whether the cache holds the CPU generation of these inputs, so the compiled pipeline
/// starts without the generator
fn warm(opts: &CheckOptions, inputs: &Inputs) -> bool {
    if opts.no_cache {
        return false;
    }
    let Ok(gen_bin) = generator::locate() else {
        return false;
    };
    let Ok(cache) = Cache::locate(opts.cache_dir.as_deref()) else {
        return false;
    };
    let Ok(bundled) = runtime::bundled(&cache) else {
        return false;
    };
    let key = generator::input_key(
        &gen_bin,
        &inputs.spec,
        &inputs.cfg,
        &opts.generator,
        &bundled.modules_dir(),
        Some(Lowering::Lir),
    );
    key.zip(cache.known_exe_digest(&gen_bin))
        .is_some_and(|(k, d)| cache.recorded(&k.key(&d)).is_some())
}

/// The generator and inputs that evaluate the check's ALIAS over the counterexample `trace`
/// shows, its POSTCONDITIONs and, under `--tlc-ints`, the integer error behind `verdict`
/// once it is done, as for a compiled check; `None` when the check needs none of them, so a
/// plain check, one with an ALIAS and no trace to show, or one under `--tlc-ints` that ends
/// in no error, never looks for the generator
fn after_check(
    opts: &CheckOptions,
    generator: &mut generator::CheckGenerator,
    inputs: &Inputs,
    trace: bool,
    verdict: &Verdict,
) -> Result<Option<AfterCheck>, Stop> {
    let needed = (opts.generator.ints == Ints::Tlc && crate::explain::applies(verdict))
        || (trace && crate::alias::configured(&inputs.cfg).is_some())
        || !crate::postcondition::configured(&inputs.cfg).is_empty();
    if !needed {
        return Ok(None);
    }
    let usage = |m: String| Stop::new(StopKind::Usage, m);
    let generator = generator.get()?;
    let cache = Cache::locate(opts.cache_dir.as_deref()).map_err(|e| usage(format!("{e:#}")))?;
    let bundled =
        runtime::bundled(&cache).map_err(|e| Stop::new(StopKind::Build, format!("{e:#}")))?;
    Ok(Some(AfterCheck {
        generator,
        spec: inputs.spec.clone(),
        cfg: inputs.cfg.clone(),
        flags: opts.generator.clone(),
        bundled: bundled.modules_dir(),
        cache,
    }))
}

/// Tier 0 before the compiled pipeline: the verdict when the interpreter reached one, or
/// `None` for the pipeline to check the spec
pub(crate) fn before(
    opts: &CheckOptions,
    generator: &mut generator::CheckGenerator,
    report: &mut Draft,
    after: &mut Option<AfterCheck>,
) -> Result<Option<Verdict>, Stop> {
    let only = opts.cpu_backend == CpuBackendChoice::Interp;
    if opts.backend == BackendChoice::Gpu || (!only && opts.cpu_backend != CpuBackendChoice::Auto) {
        return Ok(None);
    }
    if let Some(flag) = unfit(opts) {
        return match only {
            true => Err(Stop::new(
                StopKind::Usage,
                format!("--cpu-backend interp does not support {flag}"),
            )
            .with_hint("use --cpu-backend auto or jit")),
            false => Ok(None),
        };
    }
    if !only && disabled() {
        return Ok(None);
    }
    // a missing spec or cfg is the pipeline's to report, as it always was
    let inputs = match Inputs::resolve(&opts.spec, opts.cfg.as_deref()) {
        Ok(i) => i,
        Err(e) if only => return Err(e),
        Err(_) => return Ok(None),
    };
    if !only && warm(opts, &inputs) {
        return Ok(None);
    }
    let limits = match only {
        true => warpspec_interp::Limits::default(),
        false => warpspec_interp::Limits {
            max_distinct: Some(limit_var(ENV_MAX_STATES, MAX_STATES)),
            max_elapsed: Some(Duration::from_millis(limit_var(ENV_MAX_MS, MAX_MS))),
        },
    };
    let how = if only { Use::Only } else { Use::Cold };
    run(opts, generator, report, after, &inputs, how, limits)
}

/// Why the compiled pipeline's verdict `v` is one the interpreter may answer instead: the
/// generator refused the spec, or the runner met a value its encoding cannot hold, which it
/// reports as TLC's evaluation error since it cannot tell the two apart
fn handed_on(v: &Verdict) -> Option<String> {
    match v {
        Verdict::Stopped(s) if s.kind == StopKind::Generation => Some(format!(
            "the compiled pipeline refused the spec ({})",
            first_line(&s.message)
        )),
        Verdict::Error(EvalError::EncodingOverflow(_)) => {
            Some("the compiled model's state encoding overflowed".to_string())
        }
        _ => None,
    }
}

/// Tier 0 after the compiled pipeline: when it refused the spec or overflowed, the
/// interpreter's verdict, which it reaches with no limit, else `v` as it was
pub(crate) fn fallback(
    opts: &CheckOptions,
    generator: &mut generator::CheckGenerator,
    report: &mut Draft,
    after: &mut Option<AfterCheck>,
    v: Verdict,
) -> Verdict {
    let Some(why) = handed_on(&v) else {
        return v;
    };
    // an explicit --gpu is never answered on the CPU
    let eligible = opts.backend != BackendChoice::Gpu
        && matches!(
            opts.cpu_backend,
            CpuBackendChoice::Auto | CpuBackendChoice::Interp
        )
        && unfit(opts).is_none()
        && !disabled();
    if !eligible {
        return v;
    }
    let Ok(inputs) = Inputs::resolve(&opts.spec, opts.cfg.as_deref()) else {
        return v;
    };
    let mut tried = Draft::new(Some(&opts.spec));
    let mut tried_after = None;
    let limits = warpspec_interp::Limits::default();
    match run(
        opts,
        generator,
        &mut tried,
        &mut tried_after,
        &inputs,
        Use::Fallback,
        limits,
    ) {
        Ok(Some(found)) => {
            adopt(report, tried);
            *after = tried_after;
            crate::check::note_to(
                report,
                opts,
                format!("{why}; the tier-0 interpreter checked it instead"),
            );
            if let Some(t) = report.tier0.as_mut() {
                t.reason = Some(why);
            }
            found
        }
        // a cfg error TLC stops with, or `--slots` filling the table as it fills the compiled
        // checker's, is the answer the compiled pipeline did not reach
        Err(stop)
            if matches!(
                stop.kind,
                StopKind::Config | StopKind::Spec | StopKind::Capacity
            ) =>
        {
            report.tier0 = tried.tier0;
            crate::check::note_to(
                report,
                opts,
                format!("{why}; the tier-0 interpreter stopped on it instead"),
            );
            if let Some(t) = report.tier0.as_mut() {
                t.outcome = Outcome::Fallback;
                t.reason = Some(why);
            }
            Verdict::Stopped(stop)
        }
        _ => {
            report.tier0 = tried.tier0.map(|t| Tier0 {
                outcome: Outcome::Refused,
                ..t
            });
            v
        }
    }
}

/// The error behind an interpreter's error verdict, in the interpreter's words
fn error_message(v: &warpspec_interp::Verdict) -> String {
    use warpspec_interp::Verdict as V;
    match v {
        V::InvariantError {
            invariant, message, ..
        } => format!("evaluating {invariant}: {message}"),
        V::NextError { message, .. } | V::InitError { message } | V::Assumption { message } => {
            message.clone()
        }
        v => format!("{v:?}"),
    }
}

/// The compiled pipeline's verdict `v` on a cold check, unless tier 0 met an evaluation
/// error TLC raises too and handed it on, and `v` is no error: the two disagree, and the
/// check stops rather than give an answer TLC does not
pub(crate) fn agree(report: &Draft, v: Verdict) -> Verdict {
    let Some(met) = report.tier0.as_ref().and_then(|t| t.handed_error.as_ref()) else {
        return v;
    };
    if matches!(v, Verdict::Error(_) | Verdict::Stopped(_)) {
        return v;
    }
    Verdict::Stopped(
        Stop::new(
            StopKind::Runner,
            format!(
                "the tier-0 interpreter met an evaluation error TLC raises ({met}), where the \
                 compiled pipeline found `{}`; the two disagree, so the check gives neither",
                v.label()
            ),
        )
        .with_hint("check this spec with TLC"),
    )
}

fn first_line(s: &str) -> &str {
    s.lines().next().unwrap_or(s)
}

/// What a fallback's check found, in place of what the compiled pipeline left
fn adopt(report: &mut Draft, tried: Draft) {
    report.spec = tried.spec;
    report.cfg = tried.cfg;
    report.backend = tried.backend;
    report.cpu_backend = tried.cpu_backend;
    report.threads = tried.threads;
    report.device = None;
    report.prints = tried.prints;
    report.trace = tried.trace;
    report.lasso_trace = None;
    report.trace_text = tried.trace_text;
    report.stopped_bfs = tried.stopped_bfs;
    report.timings.run_s = tried.timings.run_s;
    report.timings.search_s = tried.timings.search_s;
    report.notes.extend(tried.notes);
    report.tier0 = tried.tier0;
}

fn run(
    opts: &CheckOptions,
    generator: &mut generator::CheckGenerator,
    report: &mut Draft,
    after: &mut Option<AfterCheck>,
    inputs: &Inputs,
    how: Use,
    limits: warpspec_interp::Limits,
) -> Result<Option<Verdict>, Stop> {
    let start = Instant::now();
    let iopts = warpspec_interp::Options {
        lib_first: opts.generator.lib_first.clone(),
        libs: opts.generator.libs.clone(),
        skip_liveness: opts.generator.skip_liveness,
        no_deadlock: opts.no_deadlock,
        slots: opts.slots,
        after_assigned: opts.generator.after_assigned,
        max_set_size: opts
            .generator
            .max_set_size
            .unwrap_or(warpspec_interp::DEFAULT_MAX_SET_SIZE),
    };
    let res = warpspec_interp::check(&inputs.spec, &inputs.cfg, &iopts, limits);
    let seconds = start.elapsed().as_secs_f64();
    let tier0 = |outcome, reason: Option<String>| Tier0 {
        outcome,
        reason,
        seconds,
        handed_error: None,
    };
    let declined = |report: &mut Draft, outcome, why: String| {
        if opts.progress {
            eprintln!("warpspec: tier 0 {outcome}: {why}");
        }
        report.tier0 = Some(tier0(outcome, Some(why)));
        Ok(None)
    };
    let r = match (res, how) {
        (Ok(r), _) => r,
        (Err(warpspec_interp::Stop::Limit(why)), _) => {
            return declined(report, Outcome::Promoted, why);
        }
        // `--slots` fills tier 0's table where it fills the compiled checker's
        (Err(warpspec_interp::Stop::TableFull), _) => {
            report.tier0 = Some(tier0(Outcome::Checked, None));
            return Err(Stop::new(StopKind::Capacity, "table full")
                .with_hint(crate::outcome::TABLE_FULL_HINT));
        }
        // a cold check leaves the cfg's errors to the compiled pipeline, which reports them,
        // and a fallback reports them where it did not
        (Err(warpspec_interp::Stop::Spec(m)), Use::Only | Use::Fallback) => {
            report.tier0 = Some(tier0(Outcome::Checked, None));
            return Err(Stop::new(StopKind::Spec, m));
        }
        (Err(warpspec_interp::Stop::Config(m)), Use::Only | Use::Fallback) => {
            report.tier0 = Some(tier0(Outcome::Checked, None));
            return Err(Stop::new(StopKind::Config, m));
        }
        (Err(warpspec_interp::Stop::MaybeEval(why)), Use::Only) => {
            return Err(Stop::new(
                StopKind::Generation,
                format!("unsupported by the tier-0 interpreter: {why}"),
            )
            .with_hint(
                "use --cpu-backend auto, which compiles what the interpreter does not evaluate",
            ));
        }
        (Err(warpspec_interp::Stop::MaybeEval(why)), Use::Cold) => {
            declined(report, Outcome::Declined, why.clone())?;
            if let Some(t) = report.tier0.as_mut() {
                t.handed_error = Some(why);
            }
            return Ok(None);
        }
        (Err(warpspec_interp::Stop::Unsupported(why)), Use::Only) => {
            return Err(Stop::new(
                StopKind::Generation,
                format!("unsupported by the tier-0 interpreter: {why}"),
            )
            .with_hint(
                "use --cpu-backend auto, which compiles what the interpreter does not evaluate",
            ));
        }
        (Err(e), _) => return declined(report, Outcome::Declined, e.message().to_string()),
    };
    // TLC's exit for an error is the compiled pipeline's to report on a cold check, which
    // has it
    let error = !matches!(
        r.verdict,
        warpspec_interp::Verdict::Passed
            | warpspec_interp::Verdict::Violated { .. }
            | warpspec_interp::Verdict::PropertyViolated { .. }
            | warpspec_interp::Verdict::Deadlock
    );
    if how == Use::Cold && error {
        declined(
            report,
            Outcome::Declined,
            "it met an evaluation error, which the compiled pipeline reports".to_string(),
        )?;
        if let Some(t) = report.tier0.as_mut() {
            t.handed_error = Some(error_message(&r.verdict));
        }
        return Ok(None);
    }
    report.spec = Some(inputs.spec.clone());
    report.cfg = Some(inputs.cfg.clone());
    report.backend = Some("cpu");
    report.cpu_backend = Some(CpuBackend::Interp);
    report.threads = Some(1);
    report.device = None;
    // TLC pretty-prints each value to 80 columns, and the report holds a print's lines apart
    report.prints = r
        .prints
        .iter()
        .flat_map(|p| {
            let line: Vec<String> = p.iter().map(|v| tla_gpu_host::rt::ppr(v)).collect();
            line.join("  ")
                .lines()
                .map(str::to_string)
                .collect::<Vec<_>>()
        })
        .collect();
    for n in r.notes {
        crate::check::note_to(report, opts, n);
    }
    report.timings.run_s = seconds;
    report.timings.search_s = r.stats.seconds;
    report.tier0 = Some(tier0(
        if how == Use::Fallback {
            Outcome::Fallback
        } else {
            Outcome::Checked
        },
        None,
    ));
    // tier 0 keeps every state it found, so its trace needs no search of its own; it stays
    // within --trace-limit as the compiled tier's trace search does, counting those states
    match (r.trace, opts.trace_limit) {
        (Some(_), Some(limit)) if !opts.no_trace && r.stats.distinct > limit => {
            crate::check::note_to(
                report,
                opts,
                format!(
                    "no counterexample trace: the trace search passed --trace-limit ({limit} states); rerun with a higher --trace-limit, which bounds the states the trace search keeps"
                ),
            );
        }
        (Some(t), _) if !opts.no_trace => {
            report.trace = t.json.get("trace").cloned();
            report.trace_text = Some(t.text);
        }
        _ => {}
    }
    if let warpspec_interp::Verdict::InvariantError { message, .. }
    | warpspec_interp::Verdict::NextError { message, .. } = &r.verdict
    {
        crate::check::note_to(report, opts, format!("TLC's error: {message}"));
    }
    report.stopped_bfs = stopped(&r.verdict, &r.stats);
    let v = verdict(r.verdict, &r.stats);
    *after = after_check(opts, generator, inputs, report.trace.is_some(), &v)?;
    // the trace's heading is the verdict's, which the JSON and the exit code read too
    if let (Verdict::Error(EvalError::Next { .. }), Some(t)) = (&v, &mut report.trace_text) {
        let rest = t.split_once('\n').map(|(_, r)| r).unwrap_or_default();
        *t = format!("{}\n{rest}", crate::report::describe(&v));
    }
    Ok(Some(v))
}

/// The report's verdict for the interpreter's
fn verdict(v: warpspec_interp::Verdict, s: &warpspec_interp::Stats) -> Verdict {
    use warpspec_interp::Verdict as V;
    match v {
        V::Passed => Verdict::Passed(stats(s)),
        V::Violated { invariant } => Verdict::Violated {
            property: invariant,
        },
        V::Deadlock => Verdict::Deadlock,
        V::PropertyViolated { kind, property } => Verdict::PropertyViolated {
            kind: kind.name().to_string(),
            property,
            stats: Some(stats(s)),
        },
        // TLC raises an error on an initial state while it computes them, exiting 75
        V::InvariantError {
            invariant,
            initial: true,
            ..
        } => Verdict::Error(EvalError::InitInvariant(invariant)),
        V::InvariantError { invariant, .. } => Verdict::Error(EvalError::Invariant(invariant)),
        // TLC exits 14 for a false Assert computing a successor, 255 for a standard-module
        // EvalException (e.g. `\div` by 0 in Next or VIEW), and 75 for another error
        V::NextError { action, cause, .. } => Verdict::Error(EvalError::Next {
            action,
            raised: if cause.assert() {
                Raised::Assert
            } else if cause.module() {
                Raised::Module
            } else {
                Raised::Error
            },
        }),
        // TLC's error computing the initial states (exit 75), in its words
        V::InitError { message } => {
            Verdict::Error(EvalError::Init(message.trim_end_matches('.').to_string()))
        }
        V::Assumption { message } => Verdict::Error(EvalError::Assumption(message)),
    }
}

/// The totals TLC closes with after the failure `v` stopped the search, counted where it
/// stopped. TLC prints none for an initial state that violates an invariant, which it
/// reports as Init finds it, and none after a pass, whose stats are the verdict's
fn stopped(v: &warpspec_interp::Verdict, s: &warpspec_interp::Stats) -> Option<StoppedBfs> {
    use warpspec_interp::Verdict as V;
    match v {
        V::Passed | V::Assumption { .. } => None,
        // TLC prints no totals for a violation on an initial state
        V::Violated { .. } | V::PropertyViolated { .. } if s.init.is_none() => None,
        _ => Some(StoppedBfs::AtFailure(BfsTotals {
            depth: s.depth,
            generated: s.generated,
            distinct: s.distinct,
            queue: s.queue,
            init: s.init.map(init_totals),
        })),
    }
}

fn init_totals(i: warpspec_interp::InitCount) -> InitTotals {
    InitTotals {
        distinct: i.distinct,
        generated: i.generated,
    }
}

fn stats(s: &warpspec_interp::Stats) -> Stats {
    let per = |n: u64| {
        if s.seconds > 0.0 {
            n as f64 / s.seconds
        } else {
            0.0
        }
    };
    Stats {
        distinct: s.distinct,
        generated: s.generated,
        depth: s.depth,
        search: SearchStats {
            init: s.init.map(init_totals).unwrap_or_default(),
            widest_level: s.widest_level,
            seconds: s.seconds,
            distinct_per_s: per(s.distinct),
            generated_per_s: per(s.generated),
        },
        dfid: None,
    }
}

/// Tier 0's part of the JSON report
pub(crate) fn json(t: &Tier0) -> Value {
    serde_json::to_value(t).unwrap_or(Value::Null)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_tier0_report_names_its_outcome_and_reason() {
        let t = Tier0 {
            outcome: Outcome::Promoted,
            reason: Some("more than 10 distinct states".into()),
            seconds: 0.5,
            handed_error: None,
        };
        assert_eq!(
            json(&t),
            serde_json::json!({"outcome": "promoted", "reason": "more than 10 distinct states", "seconds": 0.5})
        );
        let checked = Tier0 {
            outcome: Outcome::Checked,
            reason: None,
            seconds: 0.0,
            handed_error: None,
        };
        assert_eq!(
            json(&checked),
            serde_json::json!({"outcome": "checked", "seconds": 0.0})
        );
    }
}
