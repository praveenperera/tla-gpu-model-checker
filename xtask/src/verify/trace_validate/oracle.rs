//! The TLC oracle: writes a wrapper module and config that pin TLC to one counterexample,
//! runs TLC, and turns its verdict into a pass or a diagnosis naming the failing state or step
//!
//! A safety trace replays under the model's own `INIT`/`NEXT` or `SPECIFICATION`, with a
//! `CONSTRAINT` that keeps only the trace's state at each BFS level (`TLCGet("level")`). TLC
//! reaches every state exactly when state 1 is initial and each step is a step of the
//! model's next-state relation. Index-guarded invariants and implied actions check the rest:
//! TLC checks invariants even on states a constraint excludes, so every check only claims
//! the trace's own states. A second run checks the witness at the last state.
//!
//! A lasso becomes a spec of its own, with a counter `_tv_i` walking the stem and the cycle
//! and a weakly fair step back to the cycle's start, so its only fair behavior (up to
//! stuttering) is the lasso. TLC then checks that this behavior satisfies the model's
//! `SPECIFICATION` (initial predicate, every step including the closing one, and fairness)
//! and violates the property.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::LazyLock;
use std::time::Duration;

use regex::Regex;

use super::cfg::{Behavior, TlcCfg};
use super::report::{Action, Closing, Lasso, SafetyTrace, State, Step, Witness};
use crate::util::{Waited, capture};
use crate::verify::traces::{TlcState, canon_tla, parse_tlc_trace};

/// The wrapper module's name
const MODULE: &str = "_TV";
/// The lasso spec's step counter
const COUNTER: &str = "_tv_i";

/// How TLC runs: the JVM, its classpath and the module search path
#[derive(Clone, Debug)]
pub struct Oracle {
    /// `tla2tools.jar` and any jars beside it, such as the CommunityModules
    pub classpath: Vec<PathBuf>,
    /// Directories searched for modules, after the spec's own
    pub library: Vec<PathBuf>,
    /// One TLC run's limit
    pub timeout: Duration,
}

impl Oracle {
    /// The oracle in `tools`: `tla2tools.jar`, plus `CommunityModules-deps.jar` and
    /// `tlapm-lib` when present
    pub fn in_tools(tools: &Path, timeout: Duration) -> Result<Self, String> {
        let jar = tools.join("tla2tools.jar");
        if !jar.is_file() {
            return Err(format!("{} is missing; TLC is the oracle", jar.display()));
        }
        let mut classpath = vec![jar];
        let deps = tools.join("CommunityModules-deps.jar");
        if deps.is_file() {
            classpath.push(deps);
        }
        let library = [tools.join("tlapm-lib")]
            .into_iter()
            .filter(|p| p.is_dir())
            .collect();
        Ok(Self {
            classpath,
            library,
            timeout,
        })
    }
}

/// The spec and config a counterexample came from
#[derive(Clone, Debug)]
pub struct Model<'a> {
    pub spec: &'a Path,
    pub cfg: &'a TlcCfg,
}

impl Model<'_> {
    fn module(&self) -> Result<&str, String> {
        self.spec
            .file_stem()
            .and_then(|s| s.to_str())
            .ok_or_else(|| format!("{} has no module name", self.spec.display()))
    }

    fn dir(&self) -> &Path {
        self.spec.parent().unwrap_or(Path::new("."))
    }
}

/// TLC's verdict on one run
#[derive(Clone, Debug, PartialEq, Eq)]
enum TlcError {
    /// `Model checking completed. No error has been found.`
    None,
    Invariant(String),
    InvariantEval(String),
    /// An implied action: its name, or TLC's location text for a conjunct of a formula
    ActionProperty(String),
    /// A property's initial predicate (TLC names the conjunct)
    InitialProperty(String),
    Temporal(String),
    Deadlock,
    /// Anything else, as TLC printed it
    Other(String),
}

struct TlcRun {
    error: TlcError,
    /// The error trace, when TLC printed one
    trace: Vec<TlcState>,
    /// The number of states in the error trace, 1 for an error in an initial state
    level: usize,
    distinct: Option<u64>,
    dir: PathBuf,
}

static ERROR_LINE: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(
        r"(?m)^Error: (?:Invariant (\S+) is violated|Evaluating invariant (\S+) failed|Action property (.+) is violated|Property (\S+) is violated by the initial state|Temporal property (\S+) was violated|(Deadlock reached))",
    )
    .expect("static regex")
});

static POSITION: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(r"(?m)^\d+\. Line (\d+), column \d+ to line \d+, column \d+ in (\S+)$")
        .expect("static regex")
});

static DISTINCT: LazyLock<Regex> =
    LazyLock::new(|| Regex::new(r"(\d+) distinct states? found").expect("static regex"));

/// The first `Error:` paragraph of TLC's output, joined onto one line, with SANY's first
/// complaint when the wrapper did not parse
fn first_error(out: &str) -> Option<String> {
    if let Some(start) = out
        .find("***Parse Error***")
        .or_else(|| out.find("Semantic errors:"))
    {
        let para: Vec<&str> = out[start..]
            .lines()
            .map(str::trim)
            .filter(|l| !l.is_empty())
            .take(5)
            .collect();
        return Some(para.join(" "));
    }
    let start = out.find("Error: ")?;
    let para: Vec<&str> = out[start..]
        .lines()
        .take_while(|l| !l.trim().is_empty() && !l.starts_with("Error: The behavior"))
        .take(8)
        .map(str::trim)
        .collect();
    Some(para.join(" "))
}

/// The wrapper definition whose line TLC names first among the expressions it was
/// evaluating when an error stopped it
fn evaluating(out: &str, module: &str) -> Option<String> {
    let lines: Vec<&str> = module.lines().collect();
    POSITION.captures_iter(out).find_map(|c| {
        if &c[2] != MODULE {
            return None;
        }
        let line = lines.get(c[1].parse::<usize>().ok()?.checked_sub(1)?)?;
        let (name, _) = line.split_once(" == ")?;
        name.starts_with(MODULE).then(|| name.to_string())
    })
}

fn classify(out: &str, module: &str) -> TlcError {
    if let Some(caps) = ERROR_LINE.captures(out) {
        let get = |i: usize| caps.get(i).map(|m| m.as_str().to_string());
        if let Some(n) = get(1) {
            return TlcError::Invariant(n);
        }
        if let Some(n) = get(2) {
            return TlcError::InvariantEval(n);
        }
        if let Some(n) = get(3) {
            return TlcError::ActionProperty(n);
        }
        if let Some(n) = get(4) {
            return TlcError::InitialProperty(n);
        }
        if let Some(n) = get(5) {
            return TlcError::Temporal(n);
        }
        return TlcError::Deadlock;
    }
    if out.contains("Model checking completed. No error has been found.") {
        return TlcError::None;
    }
    // an error evaluating an invariant in an initial state names no invariant, only the
    // expressions TLC was in
    if out.contains("While working on the initial state:")
        && let Some(name) = evaluating(out, module)
    {
        return TlcError::InvariantEval(name);
    }
    let tail: Vec<&str> = out.lines().rev().take(6).collect();
    TlcError::Other(first_error(out).unwrap_or_else(|| {
        tail.into_iter()
            .rev()
            .map(str::trim)
            .collect::<Vec<_>>()
            .join(" ")
    }))
}

impl Oracle {
    fn run(&self, model: &Model, dir: &Path, module: &str, cfg: &str) -> Result<TlcRun, String> {
        let _ = fs::remove_dir_all(dir);
        fs::create_dir_all(dir).map_err(|e| format!("creating {}: {e}", dir.display()))?;
        fs::write(dir.join(format!("{MODULE}.tla")), module)
            .map_err(|e| format!("writing the wrapper module: {e}"))?;
        fs::write(dir.join(format!("{MODULE}.cfg")), cfg)
            .map_err(|e| format!("writing the wrapper config: {e}"))?;
        let spec_dir = std::path::absolute(model.dir())
            .map_err(|e| format!("resolving {}: {e}", model.dir().display()))?;
        let library: Vec<String> = std::iter::once(&spec_dir)
            .chain(&self.library)
            .map(|p| p.display().to_string())
            .collect();
        let classpath: Vec<String> = self
            .classpath
            .iter()
            .map(|p| p.display().to_string())
            .collect();
        let mut cmd = Command::new("java");
        cmd.arg(format!("-DTLA-Library={}", library.join(":")))
            .args(["-XX:+UseParallelGC", "-Xmx1g", "-cp", &classpath.join(":")])
            .args([
                "tlc2.TLC",
                "-workers",
                "1",
                "-nowarning",
                "-cleanup",
                "-noTE",
            ])
            .arg("-metadir")
            .arg(dir.join("meta"))
            .args([
                "-config",
                &format!("{MODULE}.cfg"),
                &format!("{MODULE}.tla"),
            ])
            .current_dir(dir);
        let out = match capture(&mut cmd, Some(self.timeout))
            .map_err(|e| format!("starting java: {e}"))?
        {
            Waited::Done(c) => c.both(),
            Waited::TimedOut => {
                return Err(format!(
                    "TLC ran past {} s ({})",
                    self.timeout.as_secs(),
                    dir.display()
                ));
            }
        };
        fs::write(dir.join("tlc.out"), &out).map_err(|e| format!("writing tlc.out: {e}"))?;
        let trace = parse_tlc_trace(&out);
        let initial = out.contains("While working on the initial state:");
        Ok(TlcRun {
            error: classify(&out, module),
            level: if initial { 1 } else { trace.len() },
            trace,
            distinct: DISTINCT
                .captures_iter(&out)
                .last()
                .and_then(|c| c[1].parse().ok()),
            dir: dir.to_path_buf(),
        })
    }
}

/// The checks a wrapper adds, by the name TLC reports them under
#[derive(Clone, Debug, PartialEq, Eq)]
enum Check {
    /// A model invariant that must hold on the states before the last
    Invariant(String),
    /// A model `CONSTRAINT`, which must hold on every state TLC explores
    Constraint(String),
    /// The model's `ACTION_CONSTRAINT`s, on every step
    ActionConstraint,
    /// Each step is the action warpspec names for it
    Labels,
    /// The invariants listed before the violated one hold at the last state
    Order,
    /// The last state witnesses the violation
    Witness,
    /// The lasso satisfies the model's behavior spec
    Holds,
    /// The lasso violates the property
    Negated,
}

/// The wrapper's definitions and the TLC names of its checks
#[derive(Default)]
struct Checks {
    names: Vec<(String, Check)>,
}

impl Checks {
    fn add(&mut self, name: String, check: Check) -> String {
        self.names.push((name.clone(), check));
        name
    }

    fn get(&self, name: &str) -> Option<&Check> {
        self.names.iter().find(|(n, _)| n == name).map(|(_, c)| c)
    }
}

/// A pass, or the reason the counterexample is not genuine
pub type Verdict = Result<String, String>;

static DEFINITION: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(r"(?m)^[ \t]*(?:LOCAL[ \t]+)?([A-Za-z_][A-Za-z0-9_]*)[ \t]*(?:\(([^)]*)\))?[ \t]*==")
        .expect("static regex")
});
static IMPORTS: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(r"(?m)^[ \t]*(?:EXTENDS|(?:LOCAL[ \t]+)?INSTANCE)[ \t]+([A-Za-z0-9_, \t]+)")
        .expect("static regex")
});
static COMMENTS: LazyLock<Regex> =
    LazyLock::new(|| Regex::new(r"(?s)\(\*.*?\*\)|\\\*[^\n]*").expect("static regex"));

/// The operators a module and the modules beside it that it extends or instantiates define
/// at top level, with their arities
fn definitions(spec: &Path) -> BTreeMap<String, usize> {
    let dir = spec.parent().unwrap_or(Path::new("."));
    let mut out = BTreeMap::new();
    let mut todo = vec![spec.to_path_buf()];
    let mut seen = BTreeSet::new();
    while let Some(path) = todo.pop() {
        if !seen.insert(path.clone()) {
            continue;
        }
        let Ok(text) = fs::read_to_string(&path) else {
            continue;
        };
        let text = COMMENTS.replace_all(&text, "");
        for caps in DEFINITION.captures_iter(&text) {
            let arity = caps.get(2).map_or(0, |p| {
                p.as_str()
                    .split(',')
                    .filter(|s| !s.trim().is_empty())
                    .count()
            });
            out.entry(caps[1].to_string()).or_insert(arity);
        }
        for caps in IMPORTS.captures_iter(&text) {
            for name in caps[1].split(',') {
                let name = name.split_whitespace().next().unwrap_or("");
                let file = dir.join(format!("{name}.tla"));
                if !name.is_empty() && file.is_file() {
                    todo.push(file);
                }
            }
        }
    }
    out
}

/// Splits `text` at its top-level commas
fn split_args(text: &str) -> Vec<&str> {
    let b = text.as_bytes();
    let (mut depth, mut start, mut i) = (0i32, 0, 0);
    let mut out = Vec::new();
    while i < b.len() {
        match b[i] {
            b'"' => {
                i += 1;
                while i < b.len() && b[i] != b'"' {
                    i += if b[i] == b'\\' { 2 } else { 1 };
                }
            }
            b'(' | b'[' | b'{' => depth += 1,
            b')' | b']' | b'}' => depth -= 1,
            b'<' if b.get(i + 1) == Some(&b'<') => {
                depth += 1;
                i += 1;
            }
            b'>' if b.get(i + 1) == Some(&b'>') => {
                depth -= 1;
                i += 1;
            }
            b',' if depth == 0 => {
                out.push(text[start..i].trim());
                start = i + 1;
            }
            _ => {}
        }
        i += 1;
    }
    out.push(text[start..].trim());
    out
}

/// The TLA+ expression for an action name, when it is a call of a top-level operator of the
/// model with the right number of arguments
fn label_expr(label: &str, defs: &BTreeMap<String, usize>) -> Option<String> {
    let (op, args) = match label.split_once('(') {
        Some((op, rest)) => (op, Some(rest.strip_suffix(')')?)),
        None => (label, None),
    };
    let is_ident = !op.is_empty()
        && op.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'_')
        && op.bytes().any(|c| c.is_ascii_alphabetic());
    let arity = args.map_or(0, |a| split_args(a).len());
    (is_ident && defs.get(op) == Some(&arity)).then(|| label.to_string())
}

/// Bare identifiers in TLA+ value text: model values, leaving out strings, booleans and
/// record field names
pub fn bare_identifiers(text: &str, out: &mut BTreeSet<String>) {
    let b = text.as_bytes();
    let mut i = 0;
    while i < b.len() {
        if b[i] == b'"' {
            i += 1;
            while i < b.len() && b[i] != b'"' {
                i += if b[i] == b'\\' { 2 } else { 1 };
            }
            i = (i + 1).min(b.len());
        } else if b[i].is_ascii_alphabetic() || b[i] == b'_' {
            let start = i;
            while i < b.len() && (b[i].is_ascii_alphanumeric() || b[i] == b'_') {
                i += 1;
            }
            let ident = &text[start..i];
            let is_field = text[i..].trim_start().starts_with("|->");
            if !is_field && ident != "TRUE" && ident != "FALSE" {
                out.insert(ident.to_string());
            }
        } else if b[i].is_ascii_digit() {
            // a number, or an identifier that starts with digits
            while i < b.len() && (b[i].is_ascii_alphanumeric() || b[i] == b'_') {
                i += 1;
            }
        } else {
            i += 1;
        }
    }
}

/// The model values the trace's states and action arguments name that the config does not
/// already give a value
fn model_values<'a>(
    cfg: &TlcCfg,
    steps: impl Iterator<Item = &'a Step>,
    extra: &[&str],
) -> Vec<String> {
    let mut found = BTreeSet::new();
    for step in steps {
        for value in step.state.vars().values() {
            bare_identifiers(value, &mut found);
        }
        if let Action::Named(label) = &step.action
            && let Some((_, args)) = label.split_once('(')
        {
            bare_identifiers(args, &mut found);
        }
    }
    for label in extra {
        if let Some((_, args)) = label.split_once('(') {
            bare_identifiers(args, &mut found);
        }
    }
    found
        .into_iter()
        .filter(|v| !cfg.assigned.contains(v))
        .collect()
}

/// `x = (v) /\ y = (w)`, or with `x'` when `primed`
fn state_pred(state: &State, primed: bool) -> String {
    let p = if primed { "'" } else { "" };
    state
        .vars()
        .iter()
        .map(|(var, value)| format!("({var}{p} = ({value}))"))
        .collect::<Vec<_>>()
        .join(" /\\ ")
}

fn var_tuple(state: &State, counter: bool) -> String {
    let mut names: Vec<&str> = state.vars().keys().map(String::as_str).collect();
    if counter {
        names.insert(0, COUNTER);
    }
    format!("<<{}>>", names.join(", "))
}

fn conj(parts: &[String]) -> String {
    if parts.is_empty() {
        "TRUE".into()
    } else {
        parts
            .iter()
            .map(|p| format!("({p})"))
            .collect::<Vec<_>>()
            .join(" /\\ ")
    }
}

fn short(text: &str) -> String {
    const MAX: usize = 80;
    if text.chars().count() <= MAX {
        text.to_string()
    } else {
        format!("{}...", text.chars().take(MAX).collect::<String>())
    }
}

/// The variables whose values differ between two states, as `x: a -> b`
fn diff(from: &State, to: &State) -> String {
    let changed: Vec<String> = from
        .vars()
        .iter()
        .filter_map(|(var, a)| {
            let b = to.vars().get(var)?;
            (canon_tla(a) != canon_tla(b)).then(|| format!("{var}: {} -> {}", short(a), short(b)))
        })
        .collect();
    if changed.is_empty() {
        "no variable changes".into()
    } else {
        changed.join("; ")
    }
}

/// The wrapper module's header: the module, its EXTENDS and the model values it declares
fn header(model: &Model, values: &[String]) -> Result<String, String> {
    let mut out = format!(
        "---- MODULE {MODULE} ----\nEXTENDS {}, TLC\n",
        model.module()?
    );
    if !values.is_empty() {
        let _ = writeln!(out, "CONSTANTS {}", values.join(", "));
    }
    Ok(out)
}

/// The config's constants, then the model values, then the behavior unless `own_spec`
fn cfg_header(model: &Model, values: &[String], own_spec: bool) -> String {
    let mut out = String::new();
    for body in &model.cfg.constants {
        let _ = writeln!(out, "CONSTANTS\n{}", body.trim_end());
    }
    if !values.is_empty() {
        out.push_str("CONSTANTS\n");
        for v in values {
            let _ = writeln!(out, "  {v} = {v}");
        }
    }
    if own_spec {
        let _ = writeln!(out, "SPECIFICATION {MODULE}_Spec");
    } else {
        match &model.cfg.behavior {
            Behavior::InitNext { init, next } => {
                let _ = writeln!(out, "INIT {init}\nNEXT {next}");
            }
            Behavior::Specification(spec) => {
                let _ = writeln!(out, "SPECIFICATION {spec}");
            }
        }
    }
    out
}

fn last_level(run: &TlcRun) -> usize {
    run.level
}

fn location(run: &TlcRun) -> String {
    format!(" (TLC output in {})", run.dir.join("tlc.out").display())
}

/// Validates a safety trace against TLC; `work` holds each run's files
pub fn validate_safety(
    oracle: &Oracle,
    model: &Model,
    trace: &SafetyTrace,
    work: &Path,
) -> Verdict {
    let n = trace.steps.len();
    // a shortest counterexample never revisits a state, and pinning levels needs that
    for (j, later) in trace.steps.iter().enumerate() {
        for (i, earlier) in trace.steps[..j].iter().enumerate() {
            let same = earlier.state.vars().iter().all(|(var, a)| {
                later
                    .state
                    .vars()
                    .get(var)
                    .is_some_and(|b| canon_tla(a) == canon_tla(b))
            });
            if same {
                return Err(format!(
                    "state {} repeats state {}: the trace is not a simple path",
                    j + 1,
                    i + 1
                ));
            }
        }
    }

    let defs = definitions(model.spec);
    let values = model_values(model.cfg, trace.steps.iter(), &[]);
    let first = &trace.steps[0].state;
    let vars = var_tuple(first, false);

    let mut base = header(model, &values)?;
    for (k, step) in trace.steps.iter().enumerate() {
        let _ = writeln!(
            base,
            "{MODULE}_S{} == {}",
            k + 1,
            state_pred(&step.state, false)
        );
        if k > 0 {
            let _ = writeln!(
                base,
                "{MODULE}_P{} == {}",
                k + 1,
                state_pred(&step.state, true)
            );
        }
    }
    let arms: Vec<String> = (1..=n)
        .map(|k| format!("TLCGet(\"level\") = {k} -> {MODULE}_S{k}"))
        .collect();
    let _ = writeln!(
        base,
        "{MODULE}_Pinned == CASE {} [] OTHER -> FALSE",
        arms.join(" [] ")
    );
    // the trace's states up to level `upto`, with no arithmetic a model may not import
    let at_most = |upto: usize| {
        if upto == 0 {
            return "FALSE".to_string();
        }
        let arms: Vec<String> = (1..=upto)
            .map(|k| format!("TLCGet(\"level\") = {k} -> {MODULE}_S{k}"))
            .collect();
        format!("(CASE {} [] OTHER -> FALSE)", arms.join(" [] "))
    };
    let _ = writeln!(
        base,
        "{MODULE}_Last == {MODULE}_Pinned /\\ TLCGet(\"level\") = {n}"
    );
    let pair = |k: usize| format!("({MODULE}_S{k} /\\ {MODULE}_P{})", k + 1);

    // run 1: replay with the model's invariants, constraints and the action names
    let mut checks = Checks::default();
    let mut module = base.clone();
    let mut invariants = Vec::new();
    // TLC explores every state but a violating last one, which it only checks
    let explored = if trace.witness == Witness::Deadlock {
        n
    } else {
        n - 1
    };
    for (j, c) in model.cfg.constraints.iter().enumerate() {
        let name = checks.add(format!("{MODULE}_Con{j}"), Check::Constraint(c.clone()));
        let _ = writeln!(module, "{name} == {} => ({c})", at_most(explored));
        invariants.push(name);
    }
    for (j, inv) in model.cfg.invariants.iter().enumerate() {
        let name = checks.add(format!("{MODULE}_Inv{j}"), Check::Invariant(inv.clone()));
        let _ = writeln!(module, "{name} == {} => ({inv})", at_most(n - 1));
        invariants.push(name);
    }
    let mut properties = Vec::new();
    let mut labelled = 0usize;
    if n > 1 {
        if !model.cfg.action_constraints.is_empty() {
            let steps: Vec<String> = (1..n).map(pair).collect();
            let name = checks.add(format!("{MODULE}_ActCon"), Check::ActionConstraint);
            let _ = writeln!(
                module,
                "{name} == [][({}) => {}]_{vars}",
                steps.join(" \\/ "),
                conj(&model.cfg.action_constraints)
            );
            properties.push(name);
        }
        let labels: Vec<String> = trace.steps[1..]
            .iter()
            .enumerate()
            .filter_map(|(k, step)| match &step.action {
                Action::Named(label) => {
                    label_expr(label, &defs).map(|e| format!("{} => ({e})", pair(k + 1)))
                }
                Action::Initial => None,
            })
            .collect();
        labelled = labels.len();
        if !labels.is_empty() {
            let name = checks.add(format!("{MODULE}_Labels"), Check::Labels);
            let _ = writeln!(module, "{name} == [][{}]_{vars}", conj(&labels));
            properties.push(name);
        }
    }
    module.push_str("====\n");
    let mut cfg = cfg_header(model, &values, false);
    let _ = writeln!(cfg, "CONSTRAINT {MODULE}_Pinned");
    if !invariants.is_empty() {
        let _ = writeln!(cfg, "INVARIANT {}", invariants.join(" "));
    }
    if !properties.is_empty() {
        let _ = writeln!(cfg, "PROPERTY {}", properties.join(" "));
    }
    cfg.push_str("CHECK_DEADLOCK FALSE\n");
    let run = oracle.run(model, &work.join("replay"), &module, &cfg)?;
    let label_of = |level: usize| {
        trace
            .steps
            .get(level.wrapping_sub(1))
            .map_or_else(|| "?".to_string(), |s| s.action.to_string())
    };
    match (&run.error, run.distinct) {
        (TlcError::None, Some(d)) if d == n as u64 => {}
        (TlcError::None, Some(0)) => {
            return Err(format!(
                "state 1 is not an initial state of the model{}",
                location(&run)
            ));
        }
        (TlcError::None, Some(d)) if d < n as u64 => {
            let k = d as usize;
            return Err(format!(
                "step {k} -> {} ({}) is not a step of the model: TLC generates no successor of state {k} equal to state {} ({}){}",
                k + 1,
                label_of(k + 1),
                k + 1,
                diff(&trace.steps[k - 1].state, &trace.steps[k].state),
                location(&run)
            ));
        }
        (TlcError::None, d) => {
            return Err(format!(
                "TLC reached {} states for a trace of {n}; does the trace give every variable?{}",
                d.map_or_else(|| "an unknown number of".into(), |d| d.to_string()),
                location(&run)
            ));
        }
        (err, _) => return Err(diagnose_safety(err, &run, &checks, &label_of)),
    }

    let pass = format!(
        "TLC replays all {n} states and confirms the {}; {labelled}/{} action names checked",
        trace.witness,
        n - 1
    );
    if let Witness::Invariant(inv) = &trace.witness
        && !model.cfg.invariants.contains(inv)
        && model.cfg.properties.contains(inv)
    {
        return property_witness(oracle, model, &base, &values, (trace, inv), work, pass);
    }

    // run 2: the witness at the last state
    let mut module = base;
    let mut cfg = cfg_header(model, &values, false);
    let _ = writeln!(cfg, "CONSTRAINT {MODULE}_Pinned");
    let mut checks = Checks::default();
    match &trace.witness {
        Witness::Invariant(inv) | Witness::InvariantError(inv) => {
            let Some(at) = model.cfg.invariants.iter().position(|i| i == inv) else {
                return Err(format!("{inv} is not an INVARIANT of the config"));
            };
            let before = &model.cfg.invariants[..at];
            let order = checks.add(format!("{MODULE}_Order"), Check::Order);
            let _ = writeln!(module, "{order} == {MODULE}_Last => {}", conj(before));
            let witness = checks.add(format!("{MODULE}_Witness"), Check::Witness);
            let body = if matches!(trace.witness, Witness::Invariant(_)) {
                format!("~({inv})")
            } else {
                format!("({inv})")
            };
            let _ = writeln!(module, "{witness} == {MODULE}_Last => {body}");
            let _ = writeln!(cfg, "INVARIANT {order} {witness}\nCHECK_DEADLOCK FALSE");
        }
        Witness::Deadlock => cfg.push_str("CHECK_DEADLOCK TRUE\n"),
    }
    module.push_str("====\n");
    let run = oracle.run(model, &work.join("witness"), &module, &cfg)?;
    let at_last = last_level(&run) == n;
    match (&trace.witness, &run.error) {
        (Witness::Invariant(_), TlcError::None) if run.distinct == Some(n as u64) => Ok(pass),
        (Witness::InvariantError(_), TlcError::InvariantEval(name))
            if checks.get(name) == Some(&Check::Witness) && at_last =>
        {
            Ok(pass)
        }
        (Witness::Deadlock, TlcError::Deadlock) if at_last => Ok(pass),
        (Witness::Invariant(inv), TlcError::Invariant(name))
            if checks.get(name) == Some(&Check::Witness) =>
        {
            Err(format!(
                "state {n} satisfies {inv}: it does not violate the invariant{}",
                location(&run)
            ))
        }
        (Witness::InvariantError(inv), TlcError::None) => Err(format!(
            "TLC evaluates {inv} in state {n} without error{}",
            location(&run)
        )),
        (Witness::InvariantError(inv), TlcError::Invariant(name))
            if checks.get(name) == Some(&Check::Witness) =>
        {
            Err(format!(
                "TLC evaluates {inv} to FALSE in state {n}: a violation, not an evaluation error{}",
                location(&run)
            ))
        }
        (_, TlcError::Invariant(name)) if checks.get(name) == Some(&Check::Order) => Err(format!(
            "an invariant listed before the {} in the config already fails in state {n}, so TLC would report that one{}",
            trace.witness,
            location(&run)
        )),
        (Witness::Deadlock, TlcError::None) => Err(format!(
            "state {n} is not a deadlock: TLC finds a successor{}",
            location(&run)
        )),
        (_, err) => Err(diagnose_safety(err, &run, &checks, &label_of)),
    }
}

/// Whether TLC printed `state`: every variable of it, canonically equal
fn same_state(tlc: Option<&TlcState>, state: &State) -> bool {
    tlc.is_some_and(|t| {
        state.vars().iter().all(|(var, value)| {
            t.vars
                .get(var)
                .is_some_and(|got| canon_tla(got) == canon_tla(value))
        })
    })
}

/// The witness for a `[]P` PROPERTY, which TLC checks as an invariant on every state it
/// generates, those the pinning constraint excludes included: TLC must report it on the
/// trace's last state
fn property_witness(
    oracle: &Oracle,
    model: &Model,
    base: &str,
    values: &[String],
    (trace, property): (&SafetyTrace, &str),
    work: &Path,
    pass: String,
) -> Verdict {
    let n = trace.steps.len();
    let mut cfg = cfg_header(model, values, false);
    let _ = writeln!(
        cfg,
        "CONSTRAINT {MODULE}_Pinned\nPROPERTY {property}\nCHECK_DEADLOCK FALSE"
    );
    let run = oracle.run(model, &work.join("witness"), &format!("{base}====\n"), &cfg)?;
    let level = last_level(&run);
    let at = location(&run);
    match &run.error {
        TlcError::Invariant(name) if name == property && level == n => {
            if same_state(run.trace.last(), &trace.steps[n - 1].state) {
                Ok(pass)
            } else {
                Err(format!(
                    "TLC reports {property} on another successor of state {} first, so state {n} is unconfirmed{at}",
                    n - 1
                ))
            }
        }
        TlcError::Invariant(name) if name == property && level > n => Err(format!(
            "state {n} satisfies {property}: TLC finds it violated only past the trace's end, after {level} states{at}"
        )),
        TlcError::Invariant(name) if name == property => Err(format!(
            "TLC finds {property} violated by a behavior of {level} states, before state {n} of the trace{at}"
        )),
        TlcError::None => Err(format!(
            "state {n} satisfies {property}: it does not violate the property{at}"
        )),
        err => Err(diagnose_safety(err, &run, &Checks::default(), &|_| {
            "?".to_string()
        })),
    }
}

fn diagnose_safety(
    err: &TlcError,
    run: &TlcRun,
    checks: &Checks,
    label_of: &dyn Fn(usize) -> String,
) -> String {
    let level = last_level(run);
    let at = location(run);
    match err {
        TlcError::Invariant(name) | TlcError::InvariantEval(name) => {
            let eval = matches!(err, TlcError::InvariantEval(_));
            match checks.get(name) {
                Some(Check::Invariant(inv)) if eval => {
                    format!("evaluating invariant {inv} in state {level} is an error in TLC{at}")
                }
                Some(Check::Invariant(inv)) => format!(
                    "state {level} violates invariant {inv} before the end of the trace{at}"
                ),
                Some(Check::Constraint(c)) => format!(
                    "state {level} violates CONSTRAINT {c}, so TLC would not explore past it{at}"
                ),
                _ => format!("TLC reports invariant {name} in state {level}{at}"),
            }
        }
        TlcError::ActionProperty(name) => match checks.get(name) {
            Some(Check::Labels) => format!(
                "step {} -> {level} is not the action {} the trace names{at}",
                level.saturating_sub(1),
                label_of(level)
            ),
            Some(Check::ActionConstraint) => format!(
                "step {} -> {level} violates the ACTION_CONSTRAINT{at}",
                level.saturating_sub(1)
            ),
            _ => format!("TLC reports action property {name} at state {level}{at}"),
        },
        TlcError::Deadlock => {
            format!("state {level} is a deadlock before the end of the trace{at}")
        }
        TlcError::None => format!("TLC finds no error{at}"),
        TlcError::InitialProperty(p) | TlcError::Temporal(p) => {
            format!("TLC reports property {p}{at}")
        }
        TlcError::Other(text) => format!("TLC: {}{at}", short_line(text)),
    }
}

fn short_line(text: &str) -> String {
    const MAX: usize = 300;
    if text.chars().count() <= MAX {
        text.to_string()
    } else {
        format!("{}...", text.chars().take(MAX).collect::<String>())
    }
}

/// Validates a liveness lasso against TLC; `work` holds the run's files
pub fn validate_lasso(oracle: &Oracle, model: &Model, lasso: &Lasso, work: &Path) -> Verdict {
    if !model.cfg.properties.contains(&lasso.property) {
        return Err(format!(
            "{} is not a PROPERTY of the config",
            lasso.property
        ));
    }
    let steps: Vec<&Step> = lasso.steps().collect();
    let len = steps.len();
    let back = lasso.loop_back();
    let defs = definitions(model.spec);
    let closing_label = match &lasso.closing {
        Closing::Named(label) => Some(label.as_str()),
        Closing::Stutter => None,
    };
    let values = model_values(model.cfg, steps.iter().copied(), closing_label.as_slice());
    let first = &steps[0].state;
    let model_vars = var_tuple(first, false);
    let all_vars = var_tuple(first, true);

    let mut module = header(model, &values)?;
    let _ = writeln!(module, "VARIABLE {COUNTER}");
    let _ = writeln!(
        module,
        "{MODULE}_Init == ({COUNTER} = 1) /\\ {}",
        state_pred(first, false)
    );
    let mut arms: Vec<String> = (1..len)
        .map(|k| {
            format!(
                "(({COUNTER} = {k}) /\\ ({COUNTER}' = {}) /\\ {})",
                k + 1,
                state_pred(&steps[k].state, true)
            )
        })
        .collect();
    arms.push(format!(
        "(({COUNTER} = {len}) /\\ ({COUNTER}' = {back}) /\\ {})",
        state_pred(&steps[back - 1].state, true)
    ));
    let _ = writeln!(module, "{MODULE}_Next == {}", arms.join(" \\/ "));
    let _ = writeln!(
        module,
        "{MODULE}_Spec == {MODULE}_Init /\\ [][{MODULE}_Next]_{all_vars} /\\ WF_{all_vars}({MODULE}_Next)"
    );

    let mut checks = Checks::default();
    let behavior = match &model.cfg.behavior {
        Behavior::Specification(spec) => spec.clone(),
        Behavior::InitNext { init, next } => format!("{init} /\\ [][{next}]_{model_vars}"),
    };
    let holds = checks.add(format!("{MODULE}_Holds"), Check::Holds);
    let _ = writeln!(module, "{holds} == {behavior}");
    let mut invariants = Vec::new();
    for (j, c) in model.cfg.constraints.iter().enumerate() {
        let name = checks.add(format!("{MODULE}_Con{j}"), Check::Constraint(c.clone()));
        let _ = writeln!(module, "{name} == {c}");
        invariants.push(name);
    }
    let mut properties = vec![holds];
    if !model.cfg.action_constraints.is_empty() {
        let name = checks.add(format!("{MODULE}_ActCon"), Check::ActionConstraint);
        let _ = writeln!(
            module,
            "{name} == [][{}]_{model_vars}",
            conj(&model.cfg.action_constraints)
        );
        properties.push(name);
    }
    // the action into state k + 1, then the closing step
    let named = steps[1..]
        .iter()
        .enumerate()
        .filter_map(|(k, s)| match &s.action {
            Action::Named(l) => Some((k + 1, k + 2, l.as_str())),
            Action::Initial => None,
        })
        .chain(closing_label.map(|l| (len, back, l)));
    let labels: Vec<String> = named
        .filter_map(|(from, to, label)| {
            label_expr(label, &defs)
                .map(|e| format!("(({COUNTER} = {from}) /\\ ({COUNTER}' = {to})) => ({e})"))
        })
        .collect();
    let labelled = labels.len();
    let total = len - 1 + usize::from(closing_label.is_some());
    if !labels.is_empty() {
        let name = checks.add(format!("{MODULE}_Labels"), Check::Labels);
        let _ = writeln!(module, "{name} == [][{}]_{all_vars}", conj(&labels));
        properties.push(name);
    }
    let negated = checks.add(format!("{MODULE}_Neg"), Check::Negated);
    let _ = writeln!(module, "{negated} == ~({})", lasso.property);
    properties.push(negated);
    module.push_str("====\n");

    let mut cfg = cfg_header(model, &values, true);
    if !invariants.is_empty() {
        let _ = writeln!(cfg, "INVARIANT {}", invariants.join(" "));
    }
    let _ = writeln!(cfg, "PROPERTY {}", properties.join(" "));
    let run = oracle.run(model, &work.join("lasso"), &module, &cfg)?;

    let at = location(&run);
    let spec_name = match &model.cfg.behavior {
        Behavior::Specification(s) => s.clone(),
        Behavior::InitNext { init, next } => format!("{init} /\\ [][{next}]_vars"),
    };
    // the counter's last two values in TLC's error trace: the failing step
    let counters: Vec<usize> = run
        .trace
        .iter()
        .filter_map(|s| s.vars.get(COUNTER).and_then(|v| v.trim().parse().ok()))
        .collect();
    let step = || match counters.as_slice() {
        [.., a, b] if *a == len && *b == back => {
            format!("the closing step {a} -> {b}")
        }
        [.., a, b] => format!("step {a} -> {b}"),
        _ => "a step".into(),
    };
    let label_of = |to: usize| {
        steps
            .get(to.wrapping_sub(1))
            .map_or_else(|| "?".to_string(), |s| s.action.to_string())
    };
    match &run.error {
        TlcError::None if run.distinct == Some(len as u64) => Ok(format!(
            "TLC confirms the lasso ({} stem + {} cycle states) is a fair behavior of {spec_name} that violates {}; {labelled}/{total} action names checked",
            lasso.stem.len(),
            lasso.cycle.len(),
            lasso.property
        )),
        TlcError::None => Err(format!(
            "TLC reached {:?} states for a lasso of {len}{at}",
            run.distinct
        )),
        TlcError::InitialProperty(_) => Err(format!(
            "state 1 is not an initial state of {spec_name}{at}"
        )),
        TlcError::ActionProperty(name) => match checks.get(name) {
            Some(Check::Labels) => {
                let to = counters.last().copied().unwrap_or(0);
                let label =
                    if counters.len() >= 2 && counters[counters.len() - 2] == len && to == back {
                        closing_label.unwrap_or("?").to_string()
                    } else {
                        label_of(to)
                    };
                Err(format!(
                    "{} is not the action {label} the lasso names{at}",
                    step()
                ))
            }
            Some(Check::ActionConstraint) => {
                Err(format!("{} violates the ACTION_CONSTRAINT{at}", step()))
            }
            _ => {
                let (a, b) = match counters.as_slice() {
                    [.., a, b] => (*a, *b),
                    _ => (0, 0),
                };
                let changed = match (steps.get(a.wrapping_sub(1)), steps.get(b.wrapping_sub(1))) {
                    (Some(x), Some(y)) => format!(" ({})", diff(&x.state, &y.state)),
                    _ => String::new(),
                };
                Err(format!(
                    "{} is not a [Next]_vars step of {spec_name}{changed}{at}",
                    step()
                ))
            }
        },
        TlcError::Temporal(name) => match checks.get(name) {
            Some(Check::Holds) => Err(format!(
                "the lasso is not a fair behavior: it violates the fairness conditions of {spec_name}{at}"
            )),
            Some(Check::Negated) => Err(format!(
                "the lasso satisfies {}: it is not a counterexample{at}",
                lasso.property
            )),
            _ => Err(format!("TLC reports temporal property {name}{at}")),
        },
        TlcError::Invariant(name) | TlcError::InvariantEval(name) => match checks.get(name) {
            Some(Check::Constraint(c)) => Err(format!(
                "lasso state {} violates CONSTRAINT {c}{at}",
                counters.last().copied().unwrap_or(0)
            )),
            _ => Err(format!("TLC reports invariant {name}{at}")),
        },
        TlcError::Deadlock => Err(format!("TLC reports a deadlock in the lasso spec{at}")),
        TlcError::Other(text) => Err(format!("TLC: {}{at}", short_line(text))),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn classifies_tlc_verdicts() {
        assert_eq!(
            classify(
                "Error: Invariant Inv is violated by the initial state:\nx = 1\n",
                ""
            ),
            TlcError::Invariant("Inv".into())
        );
        assert_eq!(
            classify("Error: Evaluating invariant Inv failed.\n", ""),
            TlcError::InvariantEval("Inv".into())
        );
        assert_eq!(
            classify(
                "Error: Action property line 3, col 1 to line 3, col 9 of module M is violated.\n",
                ""
            ),
            TlcError::ActionProperty("line 3, col 1 to line 3, col 9 of module M".into())
        );
        assert_eq!(
            classify(
                "Error: Property Init is violated by the initial state:\n",
                ""
            ),
            TlcError::InitialProperty("Init".into())
        );
        assert_eq!(
            classify("Error: Temporal property _TV_Neg was violated.\n", ""),
            TlcError::Temporal("_TV_Neg".into())
        );
        assert_eq!(
            classify("Error: Deadlock reached.\n", ""),
            TlcError::Deadlock
        );
        assert_eq!(
            classify("Model checking completed. No error has been found.\n", ""),
            TlcError::None
        );
        assert_eq!(
            classify(
                "Error: TLC threw an unexpected exception.\nThe exception was boom\n\nmore",
                ""
            ),
            TlcError::Other(
                "Error: TLC threw an unexpected exception. The exception was boom".into()
            )
        );
    }

    #[test]
    fn checks_labels_against_definitions() {
        let defs = BTreeMap::from([("Send".to_string(), 2), ("Inc".to_string(), 0)]);
        assert_eq!(
            label_expr("Send(p1,0)", &defs).as_deref(),
            Some("Send(p1,0)")
        );
        assert_eq!(
            label_expr("Send(<<1, 2>>,{3, 4})", &defs).as_deref(),
            Some("Send(<<1, 2>>,{3, 4})")
        );
        assert_eq!(label_expr("Send(p1)", &defs), None);
        assert_eq!(label_expr("Inc", &defs).as_deref(), Some("Inc"));
        assert_eq!(label_expr("Other", &defs), None);
        assert_eq!(label_expr("Inc line 3", &defs), None);
    }

    #[test]
    fn finds_model_values_but_not_fields_strings_or_numbers() {
        let mut found = BTreeSet::new();
        bare_identifiers(
            r#"[who |-> p1, n |-> 0, s |-> "q2", ok |-> TRUE] @@ (p3 :> {12, a_1})"#,
            &mut found,
        );
        assert_eq!(found.into_iter().collect::<Vec<_>>(), ["a_1", "p1", "p3"]);
    }
}
