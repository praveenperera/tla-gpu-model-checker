//! Init's states in the order TLC generates them
//!
//! The generated model lists the initial states the search keeps (`init()`) apart from the
//! failures of those the CONSTRAINT prunes (`SpecMeta::init_pruned`), and gives each its place
//! in Init's order (`SpecMeta::init_at`). TLC checks each state as Init generates it, does
//! Init's prints and register writes as it goes, and stops at the first failure, so a search
//! that keeps TLC's verdict, counts and prints walks them here in that order

use std::collections::HashSet;

use color_eyre::eyre::Result;
use serde_json::{Value, json};

use crate::generated::{PrunedFail, Spec};
use crate::trace::PrunedChecks;
use crate::{ERR_ENCODING, ERR_INVARIANT};

/// One of Init's states, as the generated model lists it
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Item {
    /// `init()[i]`, a state the search keeps
    Kept(usize),
    /// `init_pruned[j]`, a state the CONSTRAINT prunes that fails a check TLC makes on it
    Pruned(usize),
}

/// Init's kept states and pruned failures in Init's order, each with its place there: how many
/// initial states Init generated before it. A model that gives no places lists its kept
/// states first
pub fn items<P: Spec>() -> Vec<(u32, Item)> {
    let (kept, pruned) = (P::init().len(), P::meta().init_pruned.len());
    let at = P::meta().init_at;
    // the model ABI and the generator give a place for each, or none
    debug_assert!(at.is_empty() || at.len() == kept + pruned);
    let place = |k: usize| at.get(k).copied().unwrap_or(k as u32);
    let mut v: Vec<(u32, Item)> = (0..kept).map(|i| (place(i), Item::Kept(i))).chain((0..pruned).map(|j| (place(kept + j), Item::Pruned(j)))).collect();
    // stable, so a kept state and a pruned one never share a place, but a kept state that
    // repeats an earlier one's place keeps its order
    v.sort_by_key(|&(at, _)| at);
    v
}

/// The first failure a search that stops at it meets in Init, `F` saying how it failed
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Stop<F> {
    /// Its place in Init's order
    pub at: u32,
    /// The state that failed
    pub item: Item,
    /// How it failed
    pub fail: F,
}

/// What TLC has counted when it stops inside Init at a failure
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Cutoff {
    /// Init's states generated up to and including the failing one, pruned ones too
    pub generated: u64,
    /// The distinct kept states among them, the failing one too when the search keeps it, all
    /// still on the queue
    pub distinct: u64,
}

impl<F> Stop<F> {
    /// What TLC has counted when it stops at this failure, as an exhaustive search keeps
    /// one state of each fingerprint class
    pub fn cutoff<P: Spec>(&self) -> Cutoff {
        let init = P::init();
        let mut seen = HashSet::with_capacity(init.len());
        for (_, item) in items::<P>() {
            if let Item::Kept(i) = item {
                seen.insert(P::fingerprint(&init[i]));
            }
            if item == self.item {
                break;
            }
        }
        Cutoff { generated: (u64::from(self.at) + 1).min(P::meta().init_generated), distinct: seen.len() as u64 }
    }

    /// The error evaluating the PROPERTY's initial predicate whose atom `live_state` names by
    /// its 1-based `code` raised on this state, with what TLC had counted when it stopped
    pub fn property_error<P: Spec>(&self, code: u32) -> PropertyError {
        let atom = code.checked_sub(1).and_then(|a| P::meta().live.atom_names.get(a as usize)).copied().unwrap_or("?");
        PropertyError { atom, cutoff: self.cutoff::<P>() }
    }
}

impl Cutoff {
    /// The runner's `stopped_bfs`: TLC's totals after an error inside Init, at depth 1 with
    /// the distinct states on the queue and no count of initial states, as Init never finished
    pub fn stopped_bfs(self) -> Value {
        json!({"depth": 1, "generated": self.generated, "distinct": self.distinct, "queue": self.distinct, "init": null})
    }
}

/// An error evaluating a PROPERTY's initial predicate on an initial state, which stops TLC
/// inside Init, as an error evaluating an invariant there does
#[derive(Debug)]
pub struct PropertyError {
    /// The predicate's atom, as the model labels it
    pub atom: &'static str,
    /// What TLC had counted when it stopped
    pub cutoff: Cutoff,
}

impl std::fmt::Display for PropertyError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "checker error: error evaluating liveness atom {}{}", self.atom, crate::generated::INIT_SUFFIX)
    }
}

impl std::error::Error for PropertyError {}

/// Which of Init's kept states a walk checks
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Candidates {
    /// The first state of each fingerprint class, as an exhaustive search keeps one state of
    /// a SYMMETRY or VIEW class and TLC checks only that one
    Distinct,
    /// Every kept state Init generates, as the simulator may start a behavior from any of
    /// them and TLC's simulator checks each
    Every,
}

/// How an initial state fails a safety check
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Safety {
    /// The error bit it sets: `ERR_INVARIANT`, or `ERR_ENCODING` for a sequence the
    /// CONSTRAINT's state cut short
    pub err: u64,
    /// Its `invariants_hold` code, 0 for an encoding error
    pub inv: u32,
}

/// How an initial state fails what a run with a liveness pass checks on it: TLC checks its
/// invariants, each PROPERTY's state-predicate conjuncts, and on kept states the temporal
/// state atoms
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Live {
    Safety(Safety),
    /// The PROPERTY's conjunct at this index of `live.init` is false
    Property(usize),
    /// Evaluating a PROPERTY's initial-state conjunct failed: the code `live_state` gives,
    /// 1 + its atom
    Error(u32),
    /// Evaluating an ordinary temporal state atom failed on a kept initial state: the code
    /// `live_state` gives, 1 + its atom
    TemporalError(u32),
}

/// The safety failure, if any, a pruned initial state's code gives
fn pruned_safety<P: Spec>(code: u32) -> Option<Safety> {
    match PrunedFail::parse::<P>(code) {
        PrunedFail::Invariant(inv) => Some(Safety { err: ERR_INVARIANT, inv }),
        PrunedFail::Truncated => Some(Safety { err: ERR_ENCODING, inv: 0 }),
        // the liveness pass's, which a safety search leaves
        PrunedFail::Property { .. } => None,
    }
}

/// The safety failure, if any, of a kept initial state
fn kept_safety<P: Spec>(s: &P::St) -> Option<Safety> {
    match P::invariants_hold(s) {
        0 => None,
        inv => Some(Safety { err: ERR_INVARIANT, inv }),
    }
}

/// Checks Init's states in TLC's order, as a search that stops at the first failure does:
/// each kept state's invariants the first time its fingerprint comes, each pruned state's
/// failure as the model recorded it. Does each of Init's effects once the states generated
/// before it are checked, as TLC does them while it generates the next; at a failure, a model
/// with runtime operators halts, so nothing after it prints or writes a register. Else does
/// the rest of Init's effects and records the registers the search starts with
pub fn check<P: Spec>() -> Option<Stop<Safety>> {
    let stop = walk::<P, _>(PrunedChecks::Checked, Candidates::Distinct, kept_safety::<P>, pruned_safety::<P>);
    if stop.is_some() {
        if P::meta().runtime.is_some() {
            crate::rt::halt();
        }
    } else {
        crate::rt::start_rest();
        crate::rt::started();
    }
    stop
}

/// Checks Init's states in TLC's order with effects enabled, without halting or draining
/// pending Init effects on completion: for a driver such as simulation that already ran Init's
/// effects upfront and needs the live initial-state checks to run prints and register writes
pub fn check_safety<P: Spec>(checks: PrunedChecks, candidates: Candidates) -> Option<Stop<Safety>> {
    walk::<P, _>(checks, candidates, kept_safety::<P>, pruned_safety::<P>)
}

/// [`check_safety`] with no effects, for a search that did Init's effects before it and checks
/// the initial states again as it seeds its own set: the first failure in Init's order, which
/// it stops at rather than at the lowest code. Pruned states count only when the search `checks`
/// them, and kept ones as `candidates` says
pub fn first_failure<P: Spec>(checks: PrunedChecks, candidates: Candidates) -> Option<Stop<Safety>> {
    muted(|| check_safety::<P>(checks, candidates))
}

/// Outcome of checking a state's initial-state PROPERTY conjuncts in cfg order against the
/// `bits` and 1-based error code `err` returned by `live_state`
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum InitPropCheck {
    /// Every initial-state conjunct evaluated to true
    Holds,
    /// Conjunct `k` evaluated to false before any earlier error
    Violated(usize),
    /// Evaluating an initial-state conjunct raised an error at 1-based atom code `err`, or an
    /// earlier atom erred before this conjunct could be evaluated
    Error(u32),
}

/// Checks `init_props` in cfg order using `live_state`'s output `bits` and 1-based error code
/// `err`. `live_state` evaluates state atoms in ascending index order and stops at the first
/// error `err`, so an atom `a` was evaluated without error iff `err == 0 || a + 1 < err`
pub fn check_init_props<T>(init_props: &[(T, u32)], bits: &[u64], err: u32) -> InitPropCheck {
    for (k, &(_, a)) in init_props.iter().enumerate() {
        if err != 0 && a + 1 >= err {
            return InitPropCheck::Error(err);
        }
        if (bits[a as usize / 64] >> (a % 64)) & 1 == 0 {
            return InitPropCheck::Violated(k);
        }
    }
    InitPropCheck::Holds
}

/// Stops a search that does not check Init's states in TLC's order at the first failure
/// there ([`first_failure`]), before it seeds its own set
pub fn stop_first<P: Spec>(checks: PrunedChecks) -> Result<()> {
    match first_failure::<P>(checks, Candidates::Distinct) {
        Some(stop) => crate::generated::check_init::<P>(stop),
        None => Ok(()),
    }
}

/// [`check_safety`] with initial-state PROPERTY conjuncts checked after each state's
/// invariants, with effects enabled, for simulation's live check of every initial state
pub fn check_sim_live<P: Spec>(checks: PrunedChecks, candidates: Candidates) -> Option<Stop<Live>> {
    let live = &P::meta().live;
    let mut bits = vec![0u64; crate::fair::words(live.state_atoms)];
    let kept = |s: &P::St| {
        if let Some(f) = kept_safety::<P>(s) {
            return Some(Live::Safety(f));
        }
        if live.init.is_empty() {
            return None;
        }
        bits.fill(0);
        let e = P::live_state(s, true, &mut bits);
        match check_init_props(live.init, &bits, e) {
            InitPropCheck::Holds => None,
            InitPropCheck::Violated(k) => Some(Live::Property(k)),
            InitPropCheck::Error(code) => Some(Live::Error(code)),
        }
    };
    let pruned = |code: u32| match PrunedFail::parse::<P>(code) {
        PrunedFail::Property { k, error: None } => Some(Live::Property(k)),
        // the conjunct's atom, as `live_state` names one that fails
        PrunedFail::Property { k, error: Some(_) } => Some(Live::Error(live.init[k].1 + 1)),
        PrunedFail::Invariant(_) | PrunedFail::Truncated => pruned_safety::<P>(code).map(Live::Safety),
    };
    walk::<P, _>(checks, candidates, kept, pruned)
}

/// [`first_failure`] for a run with a liveness pass, which checks each initial state's
/// invariants, PROPERTIES' state-predicate conjuncts, and (on kept states) temporal state
/// atoms in Init's order, as TLC does, and stops at the first failure or evaluation error
pub fn first_live_failure<P: Spec>(checks: PrunedChecks, candidates: Candidates) -> Option<Stop<Live>> {
    let meta = P::meta();
    let live = &meta.live;
    let mut bits = vec![0u64; crate::fair::words(live.state_atoms)];
    let is_init_pred = |code: u32| live.init.iter().any(|&(_, a)| a + 1 == code);
    let inv_err_mask = meta.inv_eval_error | meta.inv_overflow;
    let kept = |s: &P::St| {
        if let Some(f) = kept_safety::<P>(s) {
            if f.err != ERR_INVARIANT || f.inv & inv_err_mask != 0 {
                return Some(Live::Safety(f));
            }
            if live.state_atoms > 0 {
                bits.fill(0);
                let te = P::live_state(s, false, &mut bits);
                if te != 0 {
                    return Some(Live::TemporalError(te));
                }
            }
            return Some(Live::Safety(f));
        }
        if live.state_atoms == 0 {
            return None;
        }
        bits.fill(0);
        let e = P::live_state(s, true, &mut bits);
        if !live.init.is_empty() {
            match check_init_props(live.init, &bits, e) {
                InitPropCheck::Holds => {}
                InitPropCheck::Violated(k) => {
                    if e != 0 && !is_init_pred(e) {
                        return Some(Live::TemporalError(e));
                    }
                    if e != 0 {
                        bits.fill(0);
                        let te = P::live_state(s, false, &mut bits);
                        if te != 0 {
                            return Some(Live::TemporalError(te));
                        }
                    }
                    return Some(Live::Property(k));
                }
                InitPropCheck::Error(code) => {
                    return Some(if is_init_pred(code) { Live::Error(code) } else { Live::TemporalError(code) });
                }
            }
        }
        if e != 0 {
            return Some(Live::TemporalError(e));
        }
        None
    };
    let pruned = |code: u32| match PrunedFail::parse::<P>(code) {
        PrunedFail::Property { k, error: None } => Some(Live::Property(k)),
        // the conjunct's atom, as `live_state` names one that fails
        PrunedFail::Property { k, error: Some(_) } => Some(Live::Error(live.init[k].1 + 1)),
        PrunedFail::Invariant(_) | PrunedFail::Truncated => pruned_safety::<P>(code).map(Live::Safety),
    };
    muted(|| walk::<P, _>(checks, candidates, kept, pruned))
}

/// `f` with every effect muted, as a search that did Init's effects already checks again
fn muted<T>(f: impl FnOnce() -> T) -> T {
    let was = crate::rt::mute(crate::rt::Mute::All);
    let out = f();
    crate::rt::mute(was);
    out
}

/// The first of Init's states, in Init's order, that `kept` or `pruned` says fails, doing
/// each of Init's effects once the states before it are checked. Checks the kept states
/// `candidates` names
fn walk<P: Spec, F>(checks: PrunedChecks, candidates: Candidates, mut kept: impl FnMut(&P::St) -> Option<F>, mut pruned: impl FnMut(u32) -> Option<F>) -> Option<Stop<F>> {
    let init = P::init();
    let mut seen = HashSet::with_capacity(init.len());
    for (at, item) in items::<P>() {
        crate::rt::start_through(u64::from(at));
        let fail = match item {
            Item::Kept(i) => {
                let s = &init[i];
                // under a SYMMETRY or a VIEW TLC's search checks only the first state of its class
                if candidates == Candidates::Distinct && !seen.insert(P::fingerprint(s)) {
                    continue;
                }
                kept(s)
            }
            Item::Pruned(_) if checks == PrunedChecks::Unchecked => None,
            Item::Pruned(j) => pruned(P::meta().init_pruned[j]),
        };
        if let Some(fail) = fail {
            return Some(Stop { at, item, fail });
        }
    }
    None
}
