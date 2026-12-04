//! `_POSSIBLE`: state and action predicates the search must witness at least once
//!
//! TLC wraps each `_POSSIBLE P` in `_Possible!_Track(P, "P")`, which counts in a named
//! register how often P held, and adds it to the CONSTRAINTs when P is a state predicate and to
//! the ACTION_CONSTRAINTs when it is an action (`SpecProcessor.processConfigPossible`). It is
//! TRUE, so it prunes nothing, and it is evaluated where those are: a state predicate on every
//! initial state and every successor Next generates, each copy, that the cfg's own CONSTRAINTs
//! keep; an action on every step to such a successor that the cfg's own ACTION_CONSTRAINTs
//! keep too. Once the check is done TLC checks `_Possible!_CheckName("P")` for each, in cfg
//! order, after the command line's postconditions and before the cfg's, and the first P with
//! no witness prints the counts and is TLC's error `The _POSSIBLE predicate P ... was never
//! witnessed.` (exit 10 when the check found nothing else)
//!
//! The runner's labeled search writes what TLC evaluates them on, up to where one-worker TLC
//! stops, as a witness log of JSON lines: `{"s": {var: TLA+ text}}` for each state as the search
//! meets it, numbered from 0, `{"i": n}` for each copy of an initial state, `{"e": [from, to,
//! copies]}` for each run of copies of a kept successor, and `{"inexact": why}` when where TLC
//! stopped is not known. This module evaluates each predicate over that log, as TLC would

use std::collections::{BTreeMap, HashMap, HashSet};
use std::io::BufRead;
use std::path::Path;
use std::rc::Rc;

use serde_json::Value;
use warpspec_syntax::lower::{Ast, Module};
use warpspec_syntax::resolved::Level;

use crate::alias::{const_bool, parse_value};
use crate::cv::{CV, EVAL_ERROR};
use crate::stage::{Cx, Gen, V};

/// One `_POSSIBLE` predicate, as the cfg names it
pub struct Pred<'a> {
    pub name: String,
    /// Where its definition's right-hand side is, as TLC names it
    pub location: String,
    /// The body evaluated, through the cfg's substitutions
    body: &'a Ast,
    /// An action, which TLC counts on steps, rather than a state predicate
    action: bool,
}

/// The cfg's `_POSSIBLE` predicates, in order; the generation checked each names an operator
/// without parameters below temporal level
pub fn preds<'a>(
    g: &Gen<'a>,
    modules: &[Module],
    names: &[String],
    levels: &HashMap<String, Level>,
    location: impl Fn(&[Module], &str) -> Option<String>,
) -> Result<Vec<Pred<'a>>, String> {
    names
        .iter()
        .map(|name| {
            let op = g
                .subst
                .get(name.as_str())
                .map_or(name.as_str(), String::as_str);
            let def = g
                .defs
                .get(op)
                .ok_or_else(|| format!("_POSSIBLE {name}: no operator {op} is defined"))?;
            Ok(Pred {
                name: name.clone(),
                location: location(modules, op).unwrap_or_else(|| op.to_string()),
                body: &def.body,
                action: levels.get(op).copied().unwrap_or(Level::State) >= Level::Action,
            })
        })
        .collect()
}

/// How often each predicate held, in cfg order: None for one TLC never evaluated, which
/// `_Possible!_Counts` leaves out
pub type Counts = Vec<Option<u64>>;

/// Counts each of `preds` over the witness log at `log`; an error says why TLC's counts are
/// not known, or what TLC would stop the search with evaluating a predicate
pub fn count(
    g: &Gen,
    preds: &[Pred],
    log: &Path,
    models: &HashSet<String>,
) -> Result<Counts, String> {
    let file = std::fs::File::open(log)
        .map_err(|e| format!("the run wrote no witness log ({}: {e})", log.display()))?;
    let mut states: Vec<State> = Vec::new();
    let mut counts: Counts = vec![None; preds.len()];
    let bump = |counts: &mut Counts, i: usize, held: bool, copies: u64| {
        let c = counts[i].get_or_insert(0);
        if held {
            *c += copies;
        }
    };
    for line in std::io::BufReader::new(file).lines() {
        let line = line.map_err(|e| format!("read the witness log: {e}"))?;
        let v: Value =
            serde_json::from_str(&line).map_err(|e| format!("the witness log: {e}: {line}"))?;
        if let Some(why) = v.get("inexact").and_then(Value::as_str) {
            return Err(why.to_string());
        }
        if let Some(s) = v.get("s") {
            states.push(State::parse(g, s, models)?);
        } else if let Some(i) = v.get("i").and_then(Value::as_u64) {
            let held = state_holds(g, preds, &mut states, i as usize)?;
            for (p, h) in held.iter().enumerate() {
                if let Some(h) = h {
                    bump(&mut counts, p, *h, 1);
                }
            }
        } else if let Some([a, b, m]) = v
            .get("e")
            .and_then(Value::as_array)
            .and_then(|e| <&[Value; 3]>::try_from(e.as_slice()).ok())
        {
            let ix = |x: &Value| {
                x.as_u64()
                    .map(|i| i as usize)
                    .ok_or("a witness log edge is not [from, to, copies]")
            };
            let (a, b, m) = (ix(a)?, ix(b)?, ix(m)? as u64);
            let held = state_holds(g, preds, &mut states, b)?;
            for (p, pred) in preds.iter().enumerate() {
                match (pred.action, held[p]) {
                    (false, Some(h)) => bump(&mut counts, p, h, m),
                    (false, None) => {}
                    (true, _) => {
                        let (from, to) = (state(&states, a)?, state(&states, b)?);
                        let h = holds(g, pred, &from.vals, &to.assigns)?;
                        bump(&mut counts, p, h, m);
                    }
                }
            }
        } else {
            return Err(format!(
                "the witness log has a line it does not know: {line}"
            ));
        }
    }
    Ok(counts)
}

/// `_Possible!_Counts`: each predicate TLC evaluated and its count. `CV::rec` keeps a
/// record's fields sorted, so `printed` gives the text TLC prints for it
pub fn record(preds: &[Pred], counts: &Counts) -> CV {
    match fields(preds, counts) {
        f if f.is_empty() => CV::Tup(Vec::new()),
        f => CV::rec(f),
    }
}

/// The counts as `_CheckName`'s `PrintT` prints them: TLC normalizes the record, which orders
/// its fields as it interned the names, so `rank` gives each name's place
pub fn printed(preds: &[Pred], counts: &Counts, rank: impl Fn(&str) -> Option<usize>) -> String {
    let mut f = fields(preds, counts);
    if f.is_empty() {
        return "<<>>".into();
    }
    // a name TLC interned while it read the spec has a rank, and one it did not follows
    f.sort_by_key(|(n, _)| rank(n).unwrap_or(usize::MAX));
    crate::const_eval::to_tlc_string(&CV::Rec(f))
}

fn fields(preds: &[Pred], counts: &Counts) -> Vec<(String, CV)> {
    preds
        .iter()
        .zip(counts)
        .filter_map(|(p, c)| c.map(|c| (p.name.clone(), CV::Int(c as i64))))
        .collect()
}

/// A state of the witness log, and whether each state predicate holds in it, once evaluated
struct State {
    /// Its variables, as the unprimed variables read them
    vals: Rc<BTreeMap<String, V>>,
    /// Its variables, as an action's primed variables read them
    assigns: BTreeMap<String, V>,
    held: Option<Vec<Option<bool>>>,
}

impl State {
    fn parse(g: &Gen, s: &Value, models: &HashSet<String>) -> Result<Self, String> {
        let s = s
            .as_object()
            .ok_or("a witness log state is not an object")?;
        let mut vals = BTreeMap::new();
        for v in &g.vars {
            let text = s
                .get(v)
                .and_then(Value::as_str)
                .ok_or_else(|| format!("a witness log state gives no TLA+ text for {v}"))?;
            let cv = parse_value(text, models).map_err(|m| format!("{v}: {m}"))?;
            vals.insert(v.clone(), V::C(cv));
        }
        Ok(Self {
            assigns: vals.clone(),
            vals: Rc::new(vals),
            held: None,
        })
    }
}

fn state(states: &[State], i: usize) -> Result<&State, String> {
    states
        .get(i)
        .ok_or_else(|| format!("the witness log names state {i} before it gives it"))
}

/// Whether each state predicate holds in state `i`, evaluated once; None for an action
fn state_holds(
    g: &Gen,
    preds: &[Pred],
    states: &mut [State],
    i: usize,
) -> Result<Vec<Option<bool>>, String> {
    let s = states
        .get_mut(i)
        .ok_or_else(|| format!("the witness log names state {i} before it gives it"))?;
    if let Some(h) = &s.held {
        return Ok(h.clone());
    }
    let mut held = Vec::with_capacity(preds.len());
    for p in preds {
        held.push(match p.action {
            true => None,
            false => Some(holds(g, p, &s.vals, &BTreeMap::new())?),
        });
    }
    s.held = Some(held.clone());
    Ok(held)
}

/// Whether `pred` holds on the step from `cur` to `next`, which TLC evaluates as the
/// condition of `_Track`'s IF
fn holds(
    g: &Gen,
    pred: &Pred,
    cur: &Rc<BTreeMap<String, V>>,
    next: &BTreeMap<String, V>,
) -> Result<bool, String> {
    let name = &pred.name;
    let fails = |why: &str| {
        format!(
            "evaluating _POSSIBLE {name} on a state the search met fails: {why}; TLC stops its search there with that error"
        )
    };
    let mut cx = Cx {
        over: Some(cur.clone()),
        assigns: next.clone(),
        ..Default::default()
    };
    let v = g
        .ev(&mut cx, &None, pred.body)
        .map_err(|m| match m.strip_prefix(EVAL_ERROR) {
            Some(m) => fails(m),
            None => format!("_POSSIBLE {name} cannot be evaluated: {m}"),
        })?;
    if let Some(m) = cx.failed.take() {
        return Err(fails(&m));
    }
    // over constants each check is a constant too, and one that fails is an error TLC raises
    for (code, _) in &cx.checks {
        match const_bool(code) {
            Some(true) => {}
            Some(false) => return Err(fails("an Assert is FALSE, or an evaluation error")),
            None => {
                return Err(format!(
                    "_POSSIBLE {name} cannot be evaluated: its value depends on more than a state's variables and its successor's"
                ));
            }
        }
    }
    match v {
        V::C(CV::Bool(b)) => Ok(b),
        V::C(c) => Err(fails(&format!(
            "it is {}, not a Boolean",
            crate::const_eval::to_tlc_string(&c)
        ))),
        _ => Err(format!(
            "_POSSIBLE {name} cannot be evaluated: its value depends on more than a state's variables and its successor's"
        )),
    }
}
