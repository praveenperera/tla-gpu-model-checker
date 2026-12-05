//! The breadth-first search, as warpspec's CPU runner makes it: level by level, each level's
//! states expanded in order, every successor counted as generated, duplicates and the ones a
//! CONSTRAINT prunes included, and a level's failures reported once the level is expanded,
//! a deadlock before a failed invariant before an error computing a successor

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

use hashbrown::HashTable;
use std::rc::Rc;
use std::time::{Duration, Instant};

use serde_json::{Map, Value as Json, json};

use crate::action::{Label, Sink, Succ, enumerate_init, enumerate_named};
use crate::early::{Decided, Known};
use crate::error::{Fault, R};
use crate::eval::{Ctx, Machine, St};
use crate::ir::Expr;
use crate::list::{Build, List};
use crate::live::{self, Plan, Recorder};
use crate::load::Program;
use crate::value::{Atom, Value};

/// When the interpreter gives a search up for the compiled pipeline
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Limits {
    /// The most distinct states it keeps
    pub max_distinct: Option<u64>,
    /// The longest it searches
    pub max_elapsed: Option<Duration>,
}

/// What a finished search counted, as the runner's summary counts it
#[derive(Clone, Debug, Default, PartialEq)]
pub struct Stats {
    /// Initial states, before the CONSTRAINT
    pub init: u64,
    pub distinct: u64,
    pub generated: u64,
    /// The levels expanded
    pub depth: u64,
    pub widest_level: u64,
    pub seconds: f64,
}

/// How a search ended
#[derive(Clone, Debug, PartialEq)]
pub enum Verdict {
    Passed,
    /// A state falsifies an invariant, or a PROPERTY's `[]P`
    Violated {
        invariant: String,
    },
    /// Evaluating an invariant raised an error TLC raises too, on an initial state or a
    /// later one, which TLC tells apart by its exit code
    InvariantError {
        invariant: String,
        message: String,
        initial: bool,
    },
    Deadlock,
    /// A PROPERTY's state predicate fails on an initial state, or its `[][A]_v` on a step
    PropertyViolated {
        kind: PropertyKind,
        property: String,
    },
    /// Computing a successor raised an error TLC raises too, in the named action
    NextError {
        action: Option<String>,
        message: String,
        /// A false Assert raised it, which TLC exits 14 for rather than 75
        assert: bool,
    },
    /// Computing the initial states raised an error TLC raises too
    InitError {
        message: String,
    },
    /// An ASSUME is false or fails to evaluate, in TLC's words
    Assumption {
        message: String,
    },
    /// A temporal PROPERTY fails on the behavior the lasso shows
    LivenessViolated {
        property: String,
        lasso: Lasso,
    },
}

/// A liveness counterexample: a behavior that runs through `stem` states into a cycle of
/// `cycle` states it repeats forever, as TLC prints it and as the runner's JSON
/// (`{"stem", "cycle", "back_to"}`)
#[derive(Clone, Debug, PartialEq)]
pub struct Lasso {
    pub stem: u64,
    /// At least 1: a cycle of one state stutters there
    pub cycle: u64,
    pub text: String,
    pub json: Json,
}

/// What part of a PROPERTY a [`Verdict::PropertyViolated`] names
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PropertyKind {
    /// A state predicate the PROPERTY conjoins, false on an initial state
    Initial,
    /// A `[][A]_v` the PROPERTY conjoins, false on a step
    Action,
}

impl PropertyKind {
    /// The kind as the runner's JSON names it
    pub fn name(self) -> &'static str {
        match self {
            Self::Initial => "initial",
            Self::Action => "action",
        }
    }
}

/// A counterexample: TLC's text, and the runner's JSON (`violation` and `trace`)
#[derive(Clone, Debug, PartialEq)]
pub struct Trace {
    pub text: String,
    pub json: Json,
}

/// A finished check
#[derive(Clone, Debug, PartialEq)]
pub struct Report {
    pub verdict: Verdict,
    /// What the search counted; for a failure, up to where it stopped
    pub stats: Stats,
    pub trace: Option<Trace>,
    /// What Print and PrintT printed, in order: each print's values as TLC writes them on one
    /// line, `Print(out, val)`'s two and `PrintT(out)`'s one, which TLC prints joined by two
    /// spaces after it pretty-prints each
    pub prints: Vec<Vec<String>>,
    /// How the cfg's checks were read, as the generator notes them
    pub notes: Vec<String>,
}

/// Why a check did not finish here
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Stop {
    /// The search passed a limit
    Limit(String),
    /// The spec needs what the interpreter does not evaluate
    Unsupported(String),
    /// SANY rejects the spec, with its messages
    Spec(String),
    /// The cfg does not parse, or names what the spec does not define
    Config(String),
}

impl Stop {
    /// What it says
    pub fn message(&self) -> &str {
        match self {
            Stop::Limit(m) | Stop::Unsupported(m) | Stop::Spec(m) | Stop::Config(m) => m,
        }
    }
}

/// A state of a trace, the action into it, and whether the constraints pruned it
type Step = (List<Value>, Option<Label>, bool);

/// A kept state, with how the search reached it
struct Node {
    state: List<Value>,
    /// The state it was generated from, none for an initial state
    parent: Option<u32>,
    action: Option<Label>,
}

/// A failed invariant: its code (index + 1, `EVAL` set for an evaluation error) and the state
const EVAL: u32 = 1 << 30;

/// Where a failure was met: a kept state, or a pruned one after its parent
#[derive(Clone)]
enum At {
    Kept(u32),
    Pruned {
        parent: Option<u32>,
        state: List<Value>,
        action: Option<Label>,
    },
    /// A step from kept state `parent` to a state found before, which a `[][A]_v` is checked
    /// on all the same
    Seen {
        parent: u32,
        state: List<Value>,
        action: Label,
    },
}

/// A state the search checks: one it built, or a successor where the enumeration holds it,
/// which it builds only to keep it or show it in a trace
#[derive(Clone, Copy)]
enum State<'a> {
    Built(&'a List<Value>),
    Held(Succ<'a>),
}

impl<'a> State<'a> {
    fn st(self) -> St<'a> {
        match self {
            State::Built(t) => St::Full(t),
            State::Held(t) => t.st(),
        }
    }

    /// The hash of the state as a sequence, which keys it without a VIEW or SYMMETRY
    fn hash64(self) -> u64 {
        match self {
            State::Built(t) => Value::seq_hash(t.iter()),
            State::Held(t) => t.hash64(),
        }
    }

    fn same_as(self, u: &[Value]) -> bool {
        match self {
            State::Built(t) => t[..] == *u,
            State::Held(t) => t.same_as(u),
        }
    }

    fn to_list(self) -> List<Value> {
        match self {
            State::Built(t) => t.clone(),
            State::Held(t) => t.to_list(),
        }
    }
}

/// The compound values of the kept states, each held once: a kept state takes the equal
/// value held already in place of its own, so states share their parts, and comparing a
/// successor with a kept state finds shared parts equal at once
#[derive(Default)]
struct Pool {
    table: HashTable<Value>,
}

impl Pool {
    /// The value held equal to `v`, which is held from now on when none was
    fn intern(&mut self, v: &Value) -> Value {
        if matches!(
            v,
            Value::Bool(_) | Value::Int(_) | Value::Str(_) | Value::Model(_)
        ) {
            return v.clone();
        }
        let h = v.hash64();
        if let Some(x) = self.table.find(h, |x| x == v) {
            return x.clone();
        }
        self.table.insert_unique(h, v.clone(), Value::hash64);
        v.clone()
    }

    /// State `t` with each value the one held
    fn state(&mut self, t: State<'_>) -> List<Value> {
        match t {
            State::Built(t) => t.iter().map(|v| self.intern(v)).collect(),
            State::Held(t) => t.iter().map(|v| self.intern(v)).collect(),
        }
    }
}

/// Where [`Search::admit`] put a state: kept as the state with this id, or seen before as it
enum Admitted {
    New(u32),
    Seen(u32),
}

/// The kept states, told apart by their keys: a table of their ids, by key hash
#[derive(Default)]
struct Seen {
    table: HashTable<u32>,
    /// Each kept state's key, by id, under a VIEW or SYMMETRY; empty when the key is the
    /// state itself
    keys: Vec<Value>,
}

struct Search<'m, 'p> {
    m: &'m Machine<'p>,
    prog: &'p Program,
    nodes: Vec<Node>,
    seen: Seen,
    pool: Pool,
    perms: Vec<HashMap<Atom, Value>>,
    stats: Stats,
    limits: Limits,
    start: Instant,
    /// The limit the search passed
    limit: Option<String>,
    /// The state graph the liveness checks search, recorded when the program has any
    live: Option<Recorder<'p>>,
}

/// Checks `prog`, giving up past `limits`
pub fn run(prog: &Program, limits: Limits) -> Result<Report, Stop> {
    let m = Machine::with_deadline(prog, limits.max_elapsed.map(|d| Instant::now() + d));
    // evaluation that gives up at the deadline passed the limit, whatever it was evaluating
    let (verdict, stats, trace) = run_with(&m, prog, limits).map_err(|e| match e {
        Stop::Unsupported(_) if m.expired() => Stop::Limit(format!(
            "longer than {} ms",
            limits.max_elapsed.unwrap_or_default().as_millis()
        )),
        e => e,
    })?;
    Ok(Report {
        verdict,
        stats,
        trace,
        prints: m.prints.take(),
        notes: prog.notes.clone(),
    })
}

type Found = (Verdict, Stats, Option<Trace>);

/// An error outside the search's own handling: one the interpreter cannot rank as TLC does
fn stop(f: Fault) -> Stop {
    match f {
        Fault::Unsupported(w) => Stop::Unsupported(w),
        Fault::Eval(w) | Fault::Assert(w) => {
            Stop::Unsupported(format!("an evaluation error outside a state: {w}"))
        }
    }
}

fn run_with(m: &Machine<'_>, prog: &Program, limits: Limits) -> Result<Found, Stop> {
    let start = Instant::now();
    // TLC evaluates the constant definitions before the ASSUMEs, so what they print comes
    // first; one it cannot evaluate is evaluated at its use instead
    for &id in &prog.startup {
        match m.call_global(id, &[], &None, &Ctx::CONSTANT) {
            Err(Fault::Unsupported(w)) => return Err(Stop::Unsupported(w)),
            _ => continue,
        }
    }
    // TLC checks the value each constant invariant, then each constant property, computed
    // to as it reads the cfg, before the ASSUMEs; one that failed to compute is checked on
    // each state instead
    for c in &prog.constant_checks {
        match m.call_global(c.op, &[], &None, &Ctx::CONSTANT) {
            Ok(Value::Bool(false)) => {
                return Err(Stop::Config(format!(
                    "The {} of {} is equal to FALSE",
                    c.kind.word(),
                    c.name
                )));
            }
            // a value that is no Boolean is TLC's evaluation error on the first state
            Ok(_) | Err(Fault::Eval(_) | Fault::Assert(_)) => continue,
            Err(u) => return Err(stop(u)),
        }
    }
    for (at, e) in &prog.assumes {
        let message = match m.eval(e, &None, &Ctx::CONSTANT) {
            Ok(Value::Bool(true)) => continue,
            Ok(Value::Bool(false)) => format!("Assumption {at} is false"),
            Ok(v) => {
                let mut s = String::new();
                v.write_tla(&mut s);
                format!("ASSUME at {at}: its value {s} is not a Boolean")
            }
            Err(Fault::Eval(why) | Fault::Assert(why)) => format!("ASSUME at {at}: {why}"),
            Err(u) => return Err(stop(u)),
        };
        return Ok((Verdict::Assumption { message }, Stats::default(), None));
    }
    let perms = match &prog.symmetry {
        Some(e) => permutations(m, e).map_err(stop)?,
        None => Vec::new(),
    };
    // what TLC computes once at startup is done; what follows it computes for each state
    m.stage.set(crate::eval::Stage::Search);
    let live = Plan::new(m).map_err(stop)?.map(Recorder::new);
    let mut s = Search {
        m,
        prog,
        nodes: Vec::new(),
        seen: Seen::default(),
        pool: Pool::default(),
        perms,
        stats: Stats::default(),
        limits,
        start,
        limit: None,
        live,
    };
    let r = s.search();
    if let Some(why) = s.limit.take() {
        s.stats.seconds = start.elapsed().as_secs_f64();
        return Err(Stop::Limit(why));
    }
    let (mut verdict, trace) = r.map_err(stop)?;
    // the temporal properties are checked once the search found every state, and nothing
    // else, as TLC checks them
    if let (Verdict::Passed, Some(g)) = (&verdict, &s.live)
        && let Some((property, lasso)) = live::check(m, g).map_err(stop)?
    {
        verdict = Verdict::LivenessViolated { property, lasso };
    }
    s.stats.seconds = start.elapsed().as_secs_f64();
    Ok((verdict, s.stats, trace))
}

/// The SYMMETRY's permutations, each a map of model values
fn permutations(m: &Machine<'_>, e: &Expr) -> R<Vec<HashMap<Atom, Value>>> {
    let set = m.eval(e, &None, &Ctx::CONSTANT)?;
    let mut out = Vec::new();
    for p in set.members()?.iter() {
        let mut map = HashMap::new();
        let graph = p
            .graph()
            .ok_or_else(|| Fault::unsupported("a SYMMETRY whose members are not functions"))?;
        for (k, v) in graph.iter() {
            match (k, v) {
                (Value::Model(a), Value::Model(_)) => {
                    map.insert(a.clone(), v.clone());
                }
                _ => {
                    return Err(Fault::unsupported(
                        "a SYMMETRY that permutes values other than model values",
                    ));
                }
            }
        }
        out.push(map);
    }
    group(out, &|| m.past_deadline())
}

/// The most permutations a SYMMETRY's group may have, as the generator takes
const MAX_GROUP: usize = 40_320;

/// The group the permutations `ps` generate, as TLC closes a SYMMETRY set
/// (`MVPerms.permutationSubgroup`), less the identity: over a group every state of an orbit
/// has the same images, so the least of them names the orbit whatever the order, as TLC's
/// least fingerprint does
fn group(
    ps: Vec<HashMap<Atom, Value>>,
    past_deadline: &dyn Fn() -> bool,
) -> R<Vec<HashMap<Atom, Value>>> {
    // a permutation as the atoms it moves, so ones written over different domains compare
    type Moves = BTreeMap<Atom, Atom>;
    let moves = |p: &HashMap<Atom, Value>| -> Moves {
        p.iter()
            .filter_map(|(a, v)| match v {
                Value::Model(b) if b != a => Some((a.clone(), b.clone())),
                _ => None,
            })
            .collect()
    };
    // p after q, over every atom either moves
    let after = |p: &Moves, q: &Moves| -> Moves {
        q.keys()
            .chain(p.keys())
            .filter_map(|a| {
                let b = q.get(a).unwrap_or(a);
                let c = p.get(b).unwrap_or(b);
                (c != a).then(|| (a.clone(), c.clone()))
            })
            .collect()
    };
    let gens: Vec<Moves> = ps.iter().map(moves).filter(|m| !m.is_empty()).collect();
    let mut seen: HashSet<Moves> = gens.iter().cloned().collect();
    if seen.len() > MAX_GROUP {
        return Err(Fault::unsupported(format!(
            "a SYMMETRY whose group has more than {MAX_GROUP} permutations"
        )));
    }
    let to = |m: Moves| m.into_iter().map(|(a, b)| (a, Value::Model(b))).collect();
    // every permutation of the atoms they move, as `Permutations(S)` gives, is a group
    // already, whose closure would compose each pair for nothing
    let moved: BTreeSet<&Atom> = seen.iter().flat_map(|m| m.keys()).collect();
    let whole = (1..=moved.len()).try_fold(1usize, |n, k| n.checked_mul(k));
    if whole == Some(seen.len() + 1) {
        return Ok(seen.into_iter().map(to).collect());
    }
    let mut all = gens.clone();
    let mut frontier = gens.clone();
    while !frontier.is_empty() {
        let mut next = Vec::new();
        for p in &frontier {
            if past_deadline() {
                return Err(Fault::unsupported(
                    "closing the SYMMETRY passed the time limit",
                ));
            }
            for g in &gens {
                let pg = after(g, p);
                if !pg.is_empty() && seen.insert(pg.clone()) {
                    if seen.len() > MAX_GROUP {
                        return Err(Fault::unsupported(format!(
                            "a SYMMETRY whose group has more than {MAX_GROUP} permutations"
                        )));
                    }
                    all.push(pg.clone());
                    next.push(pg);
                }
            }
        }
        frontier = next;
    }
    Ok(all.into_iter().map(to).collect())
}

/// `v` with each model value replaced as `p` maps it
fn permute(v: &Value, p: &HashMap<Atom, Value>) -> R<Value> {
    // a part without a model value is its own image, however large
    if !v.has_model() {
        return Ok(v.clone());
    }
    Ok(match v {
        Value::Model(a) => p.get(a).cloned().unwrap_or_else(|| v.clone()),
        Value::Bool(_) | Value::Int(_) | Value::Str(_) => v.clone(),
        Value::Set(xs) => Value::set(xs.iter().map(|x| permute(x, p)).collect::<R<_>>()?)?,
        Value::Seq(xs) => Value::seq(xs.iter().map(|x| permute(x, p)).collect::<R<_>>()?)?,
        Value::Rec(fs) => Value::rec(
            fs.iter()
                .map(|(n, x)| Ok((n.clone(), permute(x, p)?)))
                .collect::<R<_>>()?,
        )?,
        Value::Fun(kv) => Value::fun(
            kv.iter()
                .map(|(k, x)| Ok((permute(k, p)?, permute(x, p)?)))
                .collect::<R<_>>()?,
        )?,
        Value::Lazy(_) => permute(&v.clone().normalized()?, p)?,
    })
}

/// The failure that stops the search, met in TLC's order: a single worker's, which expands
/// the states in the order it found them and checks each successor as it generates it
enum Failure {
    Deadlock(u32),
    /// An invariant's code (index + 1, `EVAL` set for an evaluation error), where, and why
    Invariant(u32, At, String),
    /// A kept state whose successors failed to compute, in the action named, and whether a
    /// false Assert raised it
    Next(u32, Option<Rc<str>>, String, bool),
    /// The index of the PROPERTY part that fails, into the program's list of its kind
    Property(PropertyKind, usize, At),
}

impl<'m, 'p> Search<'m, 'p> {
    /// The key state `t` is told apart by when it is not the state itself: its VIEW, or
    /// under SYMMETRY the least of its permutations, with the state when building the key
    /// built it
    fn derived_key(&self, t: State<'_>) -> R<Option<(Value, Option<List<Value>>)>> {
        if let Some(v) = &self.prog.view {
            if !self.perms.is_empty() {
                return Err(Fault::unsupported("a VIEW together with a SYMMETRY"));
            }
            let cx = Ctx::succ(None, t.st());
            return Ok(Some((self.m.eval(v, &None, &cx)?.normalized()?, None)));
        }
        if self.perms.is_empty() {
            return Ok(None);
        }
        let built = t.to_list();
        let plain = Value::Seq(built.clone());
        let mut best = plain.clone();
        for p in &self.perms {
            let q = permute(&plain, p)?;
            if q < best {
                best = q;
            }
        }
        Ok(Some((best, Some(built))))
    }

    /// Keeps state `t`, reached from `parent` by `action`, unless a state with its key is
    /// kept already
    fn admit(&mut self, t: State<'_>, parent: Option<u32>, action: Option<Label>) -> R<Admitted> {
        let derived = self.derived_key(t)?;
        let hash = match &derived {
            Some((k, _)) => k.hash64(),
            None => t.hash64(),
        };
        let Search {
            nodes, seen, pool, ..
        } = self;
        let found = match &derived {
            Some((k, _)) => seen.table.find(hash, |&j| seen.keys[j as usize] == *k),
            None => seen
                .table
                .find(hash, |&j| t.same_as(&nodes[j as usize].state)),
        };
        if let Some(&j) = found {
            return Ok(Admitted::Seen(j));
        }
        let id = nodes.len() as u32;
        let state = match &derived {
            Some((_, Some(built))) => pool.state(State::Built(built)),
            _ => pool.state(t),
        };
        nodes.push(Node {
            state,
            parent,
            action,
        });
        if let Some((k, _)) = derived {
            seen.keys.push(k);
        }
        let Seen { table, keys } = seen;
        table.insert_unique(hash, id, |&j| match keys.get(j as usize) {
            Some(k) => k.hash64(),
            None => Value::seq_hash(nodes[j as usize].state.iter()),
        });
        Ok(Admitted::New(id))
    }

    /// The first invariant `t`, a state at TLC level `level`, fails, as a code, with why when
    /// it fails to evaluate
    fn invariants(&self, t: St<'_>, level: u64) -> R<Option<(u32, String)>> {
        self.m.level.set(level);
        let cx = Ctx::succ(None, t);
        for (k, (_, e)) in self.prog.invariants.iter().enumerate() {
            let code = k as u32 + 1;
            match self.m.eval(e, &None, &cx) {
                Ok(Value::Bool(true)) => {}
                Ok(Value::Bool(false)) => return Ok(Some((code, String::new()))),
                Ok(v) => {
                    return Ok(Some((
                        code | EVAL,
                        format!(
                            "The invariant {} is not a Boolean: it is a {}",
                            self.prog.invariants[k].0,
                            v.describe()
                        ),
                    )));
                }
                Err(Fault::Eval(why) | Fault::Assert(why)) => return Ok(Some((code | EVAL, why))),
                Err(u) => return Err(u),
            }
        }
        Ok(None)
    }

    /// The first PROPERTY part of `kind` that fails on the step from `s` to `t` (only `t`
    /// for an initial state's), at TLC level `level`. An error evaluating one is TLC's,
    /// which it words its own way, so the interpreter declines rather than word it
    fn properties(
        &self,
        kind: PropertyKind,
        s: Option<&[Value]>,
        t: St<'_>,
        level: u64,
    ) -> R<Option<usize>> {
        let (parts, cx) = match (kind, s) {
            (PropertyKind::Initial, _) => (&self.prog.init_props, Ctx::succ(None, t)),
            (PropertyKind::Action, Some(s)) => (&self.prog.action_props, Ctx::succ(Some(s), t)),
            (PropertyKind::Action, None) => return Ok(None),
        };
        self.m.level.set(level);
        for (k, (name, e)) in parts.iter().enumerate() {
            match self.m.eval(e, &None, &cx) {
                Ok(Value::Bool(true)) => {}
                Ok(Value::Bool(false)) => return Ok(Some(k)),
                Ok(_) | Err(Fault::Eval(_) | Fault::Assert(_)) => {
                    return Err(Fault::unsupported(format!(
                        "an error evaluating the PROPERTY {name}, which TLC words its own way"
                    )));
                }
                Err(u) => return Err(u),
            }
        }
        Ok(None)
    }

    /// Whether `t`, a state at TLC level `level`, passes the CONSTRAINTs and, from `s`, the
    /// ACTION_CONSTRAINTs
    fn in_model(&self, s: Option<&[Value]>, t: St<'_>, level: u64, known: &Known) -> R<bool> {
        self.m.level.set(level);
        // the conjuncts the enumeration asked hold, and the one after them gives its verdict
        match &known.decided {
            Some(Decided::False) => return Ok(false),
            Some(Decided::Failed(f)) => return Err(f.clone()),
            None => {}
        }
        let cx = Ctx::succ(None, t);
        for c in &self.prog.conjuncts[known.held..] {
            if !self.m.bool(c.at.expr(self.prog), &None, &cx)? {
                return Ok(false);
            }
        }
        if let Some(s) = s {
            let cx = Ctx::succ(Some(s), t);
            for c in &self.prog.action_constraints {
                if !self.m.bool(c, &None, &cx)? {
                    return Ok(false);
                }
            }
        }
        Ok(true)
    }

    /// Stops the search past its limits
    fn within_limits(&mut self) -> R<()> {
        let why = match (self.limits.max_distinct, self.limits.max_elapsed) {
            (Some(n), _) if self.nodes.len() as u64 > n => format!("more than {n} distinct states"),
            (_, Some(d)) if self.start.elapsed() > d => {
                format!("longer than {} ms", d.as_millis())
            }
            _ => return Ok(()),
        };
        self.limit = Some(why.clone());
        Err(Fault::Unsupported(why))
    }

    fn search(&mut self) -> R<(Verdict, Option<Trace>)> {
        let mut found: Option<Failure> = None;
        let mut level: Vec<u32> = Vec::new();

        // Init's states, each checked as it is generated, as TLC's TLCGet and TLCSet see them;
        // TLC counts every state Init gives as generated, a repeat too, and checks each
        // distinct one once. TLCGet("level") is 0 computing Init and 1 checking an initial
        // state
        let mut uniq: HashSet<Value, Build> = HashSet::default();
        let (m, prog) = (self.m, self.prog);
        let mut next = vec![None; prog.vars.len()];
        m.level.set(0);
        let res = {
            let this = &mut *self;
            let (found, level) = (&mut found, &mut level);
            let mut emit = |t: Succ<'_>, _: &crate::action::Act, _: &Known| -> R<bool> {
                let t: List<Value> = t.to_list();
                this.stats.generated += 1;
                if !uniq.insert(Value::Seq(t.clone())) {
                    return Ok(true);
                }
                this.stats.init += 1;
                *found = this.initial(t, level)?;
                this.m.level.set(0);
                // the limits hold within Init, which may give more states than they allow
                if found.is_none() {
                    this.within_limits()?;
                }
                Ok(found.is_none())
            };
            let mut sink = Sink::new(&mut emit);
            enumerate_init(m, &prog.init, &mut next, &mut sink)
        };
        self.stats.distinct = self.nodes.len() as u64;
        match res {
            Ok(()) => {}
            Err(Fault::Eval(message) | Fault::Assert(message)) => {
                return Ok((Verdict::InitError { message }, None));
            }
            Err(u) => return Err(u),
        }
        if let Some(f) = found {
            return self.failed(f);
        }
        self.within_limits()?;

        let start: Rc<str> = Rc::from("Next");
        let mut buf = vec![None; self.prog.vars.len()];
        while !level.is_empty() {
            self.stats.depth += 1;
            self.stats.widest_level = self.stats.widest_level.max(level.len() as u64);
            let mut next_level = Vec::new();
            for &i in &level {
                let s = self.nodes[i as usize].state.clone();
                let mut count = 0u64;
                let (m, prog) = (self.m, self.prog);
                // TLCGet("level") expanding a state is its level, the depth it was found at
                let depth = self.stats.depth;
                m.level.set(depth);
                let res = {
                    let this = &mut *self;
                    let (found, next_level) = (&mut found, &mut next_level);
                    let mut emit =
                        |t: Succ<'_>, act: &crate::action::Act, known: &Known| -> R<bool> {
                            count += 1;
                            *found = this.successor(i, &s, t, act, known, next_level)?;
                            m.level.set(depth);
                            // and within one state's successors, however many it has
                            if found.is_none() {
                                this.within_limits()?;
                            }
                            Ok(found.is_none())
                        };
                    let mut sink = Sink::new(&mut emit);
                    enumerate_named(m, &prog.next, &None, &s, &mut buf, &start, &mut sink)
                };
                self.stats.generated += count;
                self.stats.distinct = self.nodes.len() as u64;
                buf.iter_mut().for_each(|x| *x = None);
                match res {
                    Ok(()) => {}
                    Err((Fault::Unsupported(w), _)) => return Err(Fault::Unsupported(w)),
                    Err((Fault::Eval(why), act)) => {
                        return self.failed(Failure::Next(i, act, why, false));
                    }
                    Err((Fault::Assert(why), act)) => {
                        return self.failed(Failure::Next(i, act, why, true));
                    }
                }
                if let Some(f) = found {
                    return self.failed(f);
                }
                if count == 0 && self.prog.check_deadlock {
                    return self.failed(Failure::Deadlock(i));
                }
                if let Some(g) = &mut self.live {
                    g.expanded(self.m, i)?;
                }
                self.within_limits()?;
            }
            level = next_level;
        }
        Ok((Verdict::Passed, None))
    }

    /// Checks initial state `t` as TLC does when Init generates it, keeping it in `level`
    /// unless the CONSTRAINT prunes it or it was seen
    fn initial(&mut self, t: List<Value>, level: &mut Vec<u32>) -> R<Option<Failure>> {
        // an error evaluating the CONSTRAINT or VIEW of an initial state stops the run as
        // one computing Init does
        let at = if self.in_model(None, St::Full(&t), 1, &Known::NONE)? {
            match self.admit(State::Built(&t), None, None)? {
                Admitted::Seen(_) => return Ok(None),
                Admitted::New(id) => {
                    level.push(id);
                    if let Some(g) = &mut self.live {
                        g.state(self.m, id, &self.nodes[id as usize].state, true)?;
                    }
                    At::Kept(id)
                }
            }
        } else {
            At::Pruned {
                parent: None,
                state: t.clone(),
                action: None,
            }
        };
        // TLC checks a new initial state's invariants, then the PROPERTY's state predicates
        if let Some((code, why)) = self.invariants(St::Full(&t), 1)? {
            return Ok(Some(Failure::Invariant(code, at, why)));
        }
        Ok(self
            .properties(PropertyKind::Initial, None, St::Full(&t), 1)?
            .map(|k| Failure::Property(PropertyKind::Initial, k, at)))
    }

    /// Checks successor `t` of kept state `i` as TLC does when it generates it: a state the
    /// CONSTRAINT or ACTION_CONSTRAINT prunes has its invariants checked each time, and a
    /// kept one the first time; `known` is what the enumeration asked of its CONSTRAINT
    fn successor(
        &mut self,
        i: u32,
        s: &List<Value>,
        t: Succ<'_>,
        act: &crate::action::Act,
        known: &Known,
        next_level: &mut Vec<u32>,
    ) -> R<Option<Failure>> {
        // its TLC level, one past the state expanded
        let depth = self.stats.depth + 1;
        /// Where the successor went, its state built only when a failure shows it
        enum Went {
            Pruned,
            Seen,
            Kept(u32),
        }
        let at = |went: &Went| match *went {
            Went::Kept(id) => At::Kept(id),
            Went::Pruned => At::Pruned {
                parent: Some(i),
                state: t.to_list(),
                action: Some(act.label()),
            },
            Went::Seen => At::Seen {
                parent: i,
                state: t.to_list(),
                action: act.label(),
            },
        };
        // an error evaluating a constraint is one computing the successor
        let went = if !self.in_model(Some(s), t.st(), depth, known)? {
            Went::Pruned
        } else {
            let (went, to) = match self.admit(State::Held(t), Some(i), Some(act.label()))? {
                Admitted::New(id) => {
                    next_level.push(id);
                    if let Some(g) = &mut self.live {
                        g.state(self.m, id, &self.nodes[id as usize].state, false)?;
                    }
                    (Went::Kept(id), id)
                }
                Admitted::Seen(j) => (Went::Seen, j),
            };
            // the liveness graph's edge, the step Next took to a state it keeps
            if let Some(g) = &mut self.live {
                g.edge(i, to, act.label());
            }
            went
        };
        // TLC checks the invariants of a state it has not seen, then the PROPERTY's
        // [][A]_v on every step it generates
        if !matches!(went, Went::Seen)
            && let Some((code, why)) = self.invariants(t.st(), depth)?
        {
            return Ok(Some(Failure::Invariant(code, at(&went), why)));
        }
        Ok(self
            .properties(PropertyKind::Action, Some(s), t.st(), depth)?
            .map(|k| Failure::Property(PropertyKind::Action, k, at(&went))))
    }

    /// The verdict and trace for the failure that stopped the search
    fn failed(&self, f: Failure) -> R<(Verdict, Option<Trace>)> {
        Ok(match f {
            Failure::Deadlock(i) => {
                let path = self.path(&At::Kept(i));
                (Verdict::Deadlock, Some(self.render(&path, Head::Deadlock)))
            }
            Failure::Invariant(code, at, why) => {
                let name = self.prog.invariants[((code & !EVAL) - 1) as usize]
                    .0
                    .clone();
                let path = self.path(&at);
                if code & EVAL != 0 {
                    let t = self.render(&path, Head::InvariantError(&name));
                    (
                        Verdict::InvariantError {
                            invariant: name,
                            message: why,
                            initial: path.len() == 1,
                        },
                        Some(t),
                    )
                } else {
                    let t = self.render(&path, Head::Violated(&name));
                    (Verdict::Violated { invariant: name }, Some(t))
                }
            }
            Failure::Property(kind, k, at) => {
                let parts = match kind {
                    PropertyKind::Initial => &self.prog.init_props,
                    PropertyKind::Action => &self.prog.action_props,
                };
                let property = parts[k].0.clone();
                let t = self.render(&self.path(&at), Head::Property(kind, &property));
                (Verdict::PropertyViolated { kind, property }, Some(t))
            }
            Failure::Next(i, act, message, assert) => {
                let path = self.path(&At::Kept(i));
                let action = act.map(|a| a.to_string());
                let t = self.render(&path, Head::Next(action.as_deref()));
                (
                    Verdict::NextError {
                        action,
                        message,
                        assert,
                    },
                    Some(t),
                )
            }
        })
    }

    /// The states from an initial one to `at`, each with the action into it
    fn path(&self, at: &At) -> Vec<Step> {
        let mut out = Vec::new();
        let mut cur = match at {
            At::Kept(i) => Some(*i),
            At::Pruned {
                parent,
                state,
                action,
            } => {
                out.push((state.clone(), action.clone(), true));
                *parent
            }
            At::Seen {
                parent,
                state,
                action,
            } => {
                out.push((state.clone(), Some(action.clone()), false));
                Some(*parent)
            }
        };
        while let Some(i) = cur {
            let n = &self.nodes[i as usize];
            out.push((n.state.clone(), n.action.clone(), false));
            cur = n.parent;
        }
        out.reverse();
        out
    }

    fn render(&self, path: &[Step], head: Head<'_>) -> Trace {
        let n = path.len();
        let (kind, name, mut text) = match head {
            Head::Deadlock => ("deadlock", None, "Error: Deadlock reached.".to_string()),
            Head::Violated(x) => (
                "invariant",
                Some(x),
                format!("Error: Invariant {x} is violated"),
            ),
            Head::InvariantError(x) => (
                "invariant evaluation error",
                Some(x),
                format!("Error: Evaluating invariant {x} failed"),
            ),
            Head::Property(PropertyKind::Initial, x) => (
                "initial",
                Some(x),
                format!("Error: Property {x} is violated"),
            ),
            Head::Property(PropertyKind::Action, x) => (
                "action",
                Some(x),
                format!("Error: Action property {x} is violated"),
            ),
            Head::Next(Some(a)) => (
                "encoding overflow",
                Some(a),
                format!(
                    "Error: Encoding overflow computing a successor of state {n} with action {a}"
                ),
            ),
            Head::Next(None) => (
                "encoding overflow",
                None,
                format!("Error: Encoding overflow computing a successor of state {n}"),
            ),
        };
        let mut steps = Vec::new();
        for (i, (s, label, pruned)) in path.iter().enumerate() {
            let action = label.as_ref().map_or("Initial predicate", |l| &*l.name);
            let initial = matches!(
                head,
                Head::Violated(_) | Head::Property(PropertyKind::Initial, _)
            );
            if initial && n == 1 {
                text.push_str(" by the initial state:\n");
            } else {
                if i == 0 {
                    text.push_str(if matches!(head, Head::Deadlock) {
                        "\n"
                    } else {
                        ".\n"
                    });
                    text.push_str("Error: The behavior up to this point is:\n");
                }
                text.push_str(&format!("State {}: <{action}>\n", i + 1));
            }
            let (shown, vars, tla) = show_state(self.prog, s);
            text.push_str(&shown);
            text.push_str("\n\n");
            let mut step = json!({
                "action": action,
                "state": i + 1,
                "tla": tla,
                "vars": vars,
            });
            // the dumps read an action's context from the arguments it was applied to
            if let Some(call) = label.as_ref().and_then(Label::call) {
                step["call"] = json!(call);
            }
            if *pruned {
                step["pruned"] = json!(true);
            }
            steps.push(step);
        }
        let json = sorted(json!({
            "trace": steps,
            "violation": {"kind": kind, "name": name},
        }));
        Trace {
            text: text.trim_end().to_string(),
            json,
        }
    }
}

/// State `s` as TLC prints it in a trace, `/\ x = 1` a line for each variable when there
/// are several, and as the runner's JSON: each variable's value, and its TLA+ text
pub(crate) fn show_state(prog: &Program, s: &[Value]) -> (String, Json, Json) {
    let mut text = String::new();
    let mut vars = Map::new();
    let mut tla = Map::new();
    let many = prog.vars.len() > 1;
    for (k, (var, v)) in prog.vars.iter().zip(s.iter()).enumerate() {
        if k > 0 {
            text.push('\n');
        }
        if many {
            text.push_str("/\\ ");
        }
        let mut shown = String::new();
        v.write_tla(&mut shown);
        text.push_str(var);
        text.push_str(" = ");
        text.push_str(&shown);
        vars.insert(var.clone(), v.to_json());
        tla.insert(var.clone(), Json::String(shown));
    }
    (text, Json::Object(vars), Json::Object(tla))
}

#[derive(Clone, Copy)]
enum Head<'a> {
    Deadlock,
    Violated(&'a str),
    InvariantError(&'a str),
    Property(PropertyKind, &'a str),
    Next(Option<&'a str>),
}

/// `v` with every object's keys sorted, as the runner writes its JSON
fn sorted(v: Json) -> Json {
    match v {
        Json::Object(m) => {
            let mut kv: Vec<(String, Json)> = m.into_iter().map(|(k, x)| (k, sorted(x))).collect();
            kv.sort_by(|a, b| a.0.cmp(&b.0));
            Json::Object(kv.into_iter().collect())
        }
        Json::Array(xs) => Json::Array(xs.into_iter().map(sorted).collect()),
        x => x,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sorted_orders_nested_keys() {
        let v = sorted(json!({"b": {"y": 1, "x": [ {"d": 1, "c": 2} ]}, "a": 0}));
        assert_eq!(
            serde_json::to_string(&v).unwrap(),
            r#"{"a":0,"b":{"x":[{"c":2,"d":1}],"y":1}}"#
        );
    }

    #[test]
    fn permute_reorders_sets_of_model_values() {
        let i = crate::value::Interner::default();
        let (a, b) = (i.atom("a"), i.atom("b"));
        let p: HashMap<Atom, Value> = [
            (a.clone(), Value::Model(b.clone())),
            (b.clone(), Value::Model(a.clone())),
        ]
        .into_iter()
        .collect();
        let s = Value::seq(vec![Value::Model(a.clone()), Value::Int(1)]).unwrap();
        let q = permute(&s, &p).unwrap();
        assert_eq!(q, Value::seq(vec![Value::Model(b), Value::Int(1)]).unwrap());
        let _ = crate::value::eq(&q, &s).unwrap();
    }
}
