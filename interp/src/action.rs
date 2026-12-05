//! Successor enumeration, as TLC's `getNextStates`: an action's conjuncts are taken left to
//! right, `x' = e` assigns `x'` when it is not yet assigned (and compares it otherwise),
//! `x' \in S` assigns each member of `S` in turn, disjunctions and `\E` branch, `\A` is the
//! conjunction over its domain, IF and CASE pick their arm, and any other conjunct is a
//! guard. Every way to reach the end of the conjuncts with every primed variable assigned
//! is one generated successor, duplicates included, as TLC counts them
//!
//! Each successor carries the name TLC gives its action: the cfg's NEXT, or the last
//! operator reached through disjunctions, `\E` over constant domains, LETs and calls with
//! constant arguments; a conjunction, IF, CASE, `\A`, or `\E` over a domain that reads the
//! state ends the split, as does a call whose arguments read the state, once named

use std::rc::Rc;

use crate::early::{self, Known};
use crate::error::{Fault, R};
use crate::eval::{
    Binding, Closure, Ctx, Defer, Effects, Env, LetFrom, Machine, Members, St, let_frame, lookup,
    push,
};
use crate::ir::{Expr, OpId};
use crate::list::List;
use crate::value::{self, Value};

/// The action a successor comes from, as TLC splits Next into actions: the innermost
/// operator applied to constant arguments, with those arguments
#[derive(Clone, Debug)]
pub(crate) struct Act {
    pub name: Rc<str>,
    args: Option<List<Value>>,
    fixed: bool,
}

/// A step's action as a trace names it: the operator, and the arguments TLC lists as its
/// context
#[derive(Clone, Debug)]
pub(crate) struct Label {
    pub name: Rc<str>,
    pub args: Option<List<Value>>,
}

impl Label {
    /// The application, `Send(p1, <<0, 1>>)`, when the operator has parameters
    pub fn call(&self) -> Option<String> {
        let args = self.args.as_ref()?;
        let shown: Vec<String> = args.iter().map(ToString::to_string).collect();
        Some(format!("{}({})", self.name, shown.join(", ")))
    }
}

impl Act {
    pub fn new(name: &str) -> Self {
        Act {
            name: Rc::from(name),
            args: None,
            fixed: false,
        }
    }

    /// The label a successor from this action is traced under
    pub fn label(&self) -> Label {
        Label {
            name: self.name.clone(),
            args: self.args.clone(),
        }
    }

    fn enter(&self, n: &str) -> Act {
        if self.fixed {
            self.clone()
        } else {
            Act {
                name: Rc::from(n),
                args: None,
                fixed: false,
            }
        }
    }

    fn fix(&self) -> Act {
        Act {
            fixed: true,
            ..self.clone()
        }
    }
}

/// A part of an `UNCHANGED`: a variable, or another expression in its scope
enum Same<'p> {
    Var(u32),
    Expr(&'p Expr, Env<'p>),
}

/// A successor as the enumeration holds it, every variable assigned in place: the search
/// probes and checks it there, and builds a state of its own only for one it keeps
#[derive(Clone, Copy)]
pub(crate) struct Succ<'a>(&'a [Option<Value>]);

impl<'a> Succ<'a> {
    /// The successor in `next`, when every variable is assigned
    fn complete(next: &'a [Option<Value>]) -> Option<Self> {
        next.iter().all(Option::is_some).then_some(Succ(next))
    }

    /// The empty successor of an ENABLED witness, which no one reads
    const WITNESS: Succ<'static> = Succ(&[]);

    /// Variable `i`'s value
    pub fn get(self, i: usize) -> &'a Value {
        self.0[i]
            .as_ref()
            .expect("a successor has every variable assigned")
    }

    /// The values, in variable order
    pub fn iter(self) -> impl ExactSizeIterator<Item = &'a Value> + 'a {
        let all = self.0;
        (0..all.len()).map(move |i| Succ(all).get(i))
    }

    /// The successor as a state of its own
    pub fn to_list(self) -> List<Value> {
        self.iter().cloned().collect()
    }

    /// The state as `St`, which reads it in place
    pub fn st(self) -> St<'a> {
        St::Partial(self.0)
    }

    /// The hash of the state built from it, [`Value::hash64`] of its sequence
    pub fn hash64(self) -> u64 {
        Value::seq_hash(self.iter())
    }

    /// Whether it holds the values of state `t`
    pub fn same_as(self, t: &[Value]) -> bool {
        t.len() == self.0.len() && self.iter().zip(t).all(|(a, b)| a == b)
    }
}

/// Receives each successor: the next state, the action's name, and what the enumeration
/// asked of its CONSTRAINT; returns false to stop the enumeration
pub(crate) struct Sink<'s> {
    emit: &'s mut dyn FnMut(Succ<'_>, &Act, &Known) -> R<bool>,
}

impl<'s> Sink<'s> {
    pub fn new(emit: &'s mut dyn FnMut(Succ<'_>, &Act, &Known) -> R<bool>) -> Self {
        Sink { emit }
    }
}

/// A function constructor's bounds and body, with the frames it is evaluated in
type Lambda<'p> = (&'p [crate::ir::Bind], &'p Expr, Env<'p>);

/// Whether walking `e` as an action may fork, or reach what does
fn may_fork(e: &Expr) -> bool {
    match e {
        Expr::Or(_)
        | Expr::Quant(false, ..)
        | Expr::Implies(..)
        | Expr::In(..)
        | Expr::Call(..)
        | Expr::CallLocal(..)
        | Expr::App(..) => true,
        _ => {
            let mut any = false;
            e.each_child(&mut |c| any = any || may_fork(c));
            any
        }
    }
}

/// The conjuncts still to take
enum Cont<'c, 'p> {
    Exprs {
        xs: &'p [Expr],
        env: Env<'p>,
        next: Option<&'c Cont<'c, 'p>>,
    },
    Pairs {
        items: &'c [(&'p Expr, Env<'p>)],
        next: Option<&'c Cont<'c, 'p>>,
    },
}

struct Enum<'m, 'p, 's, 'k> {
    m: &'m Machine<'p>,
    s: &'m [Value],
    next: &'m mut Vec<Option<Value>>,
    sink: &'k mut Sink<'s>,
    /// Enumerating initial states: unprimed variables are the ones assigned, and read from
    /// the state being built
    init: bool,
    /// The action being evaluated where an error was raised, innermost first
    failed_in: Option<Rc<str>>,
    /// Testing ENABLED: an action that completes is a witness, whatever it left unassigned,
    /// as TLC's `enabled` takes it
    witness: bool,
    /// Enumerating Next's successors: what this branch has asked of their CONSTRAINT
    early: Option<Known>,
}

/// Enumerates the successors of state `s` under action `a`, from the partial next state
/// `next` (all unassigned on entry), naming them from `Act::new(start)`; an error comes with
/// the name of the action it was raised in
pub(crate) fn enumerate_named<'p>(
    m: &Machine<'p>,
    a: &'p Expr,
    env: &Env<'p>,
    s: &[Value],
    next: &mut Vec<Option<Value>>,
    start: &str,
    sink: &mut Sink<'_>,
) -> Result<(), (Fault, Option<Rc<str>>)> {
    let mut e = Enum {
        m,
        s,
        next,
        sink,
        init: false,
        failed_in: None,
        witness: false,
        early: m
            .prog
            .conjuncts
            .first()
            .is_some_and(|c| c.early.is_some())
            .then_some(Known::NONE),
    };
    match e.go(a, env, None, &Act::new(start)) {
        Ok(_) => Ok(()),
        Err(f) => Err((f, e.failed_in.take())),
    }
}

/// Enumerates the initial states the predicate `a` allows, as TLC's `getInitStates`: `x = e`
/// and `x \in S` assign an unassigned variable, as `x' = e` does in an action
pub(crate) fn enumerate_init<'p>(
    m: &Machine<'p>,
    a: &'p Expr,
    next: &mut Vec<Option<Value>>,
    sink: &mut Sink<'_>,
) -> R<()> {
    let mut e = Enum {
        m,
        s: &[],
        next,
        sink,
        init: true,
        failed_in: None,
        witness: false,
        early: None,
    };
    e.go(a, &None, None, &Act::new("Init"))?;
    Ok(())
}

/// The witnesses of ENABLED `a` in state `s`: each way the action completes, assigned or not,
/// given to `sink` as an empty state
pub(crate) fn witnesses<'p>(
    m: &Machine<'p>,
    a: &'p Expr,
    env: &Env<'p>,
    s: &[Value],
    next: &mut Vec<Option<Value>>,
    sink: &mut Sink<'_>,
) -> R<()> {
    let mut e = Enum {
        m,
        s,
        next,
        sink,
        init: false,
        failed_in: None,
        witness: true,
        early: None,
    };
    e.go(a, env, None, &Act::new("Next"))?;
    Ok(())
}

impl<'m, 'p, 's, 'k> Enum<'m, 'p, 's, 'k> {
    fn cx(&self) -> Ctx<'_> {
        if self.init {
            return Ctx {
                cur: St::Partial(self.next),
                next: St::None,
                primed: false,
            };
        }
        Ctx {
            cur: St::Full(self.s),
            next: St::Partial(self.next),
            primed: false,
        }
    }

    /// The variable an assignment's left side names, when it is one this mode assigns and
    /// it is not yet assigned
    fn target(&self, lhs: &'p Expr, env: &Env<'p>) -> Option<u32> {
        let i = match (self.var_of(lhs, env, false, 0)?, self.init) {
            ((i, true), false) | ((i, false), true) => i,
            _ => return None,
        };
        self.next[i as usize].is_none().then_some(i)
    }

    /// The function constructor `f` evaluates to, with the frames it is evaluated in, when TLC
    /// holds its value unbuilt: applying one in an action, TLC walks its body as an action,
    /// forking where it forks. A constant definition TLC keeps may have been built by then,
    /// so one whose body could fork is refused
    fn lambda_of(&self, f: &'p Expr, env: &Env<'p>, fuel: u32) -> R<Option<Lambda<'p>>> {
        if fuel > 8 {
            return Ok(None);
        }
        Ok(match f {
            Expr::FuncCons(binds, body) => Some((binds, body, env.clone())),
            Expr::Local(s) => match lookup(env, *s) {
                (Binding::Let(d, ..), frame) if d.params.is_empty() => {
                    self.lambda_of(&d.body, &Some(frame.clone()), fuel + 1)?
                }
                _ => None,
            },
            Expr::Call(id, args) if args.is_empty() => {
                let op = &self.m.prog.ops[*id as usize];
                match self.lambda_of(&op.body, &None, fuel + 1)? {
                    Some((_, body, _)) if op.kept && may_fork(body) => {
                        return Err(Fault::unsupported(format!(
                            "applying the constant function {} in an action, which TLC walks \
                             as an action only until it builds it",
                            op.name
                        )));
                    }
                    Some(_) if op.kept => None,
                    l => l,
                }
            }
            _ => None,
        })
    }

    /// The variable `e` names, and whether primed: through the definitions an INSTANCE
    /// substitutes for its parameters, which are calls of a definition that is a variable,
    /// and through an operator's parameter passed one, as `Set(x')` passes `x'` for `p` to
    /// assign in `p = 1`
    fn var_of(&self, e: &'p Expr, env: &Env<'p>, primed: bool, fuel: u32) -> Option<(u32, bool)> {
        match e {
            Expr::Var(i) => Some((*i, primed)),
            Expr::Primed(i) if !primed => Some((*i, true)),
            Expr::Prime(x) if !primed => self.var_of(x, env, true, fuel),
            Expr::Call(id, args) if args.is_empty() && fuel < 8 => {
                self.var_of(&self.m.prog.ops[*id as usize].body, &None, primed, fuel + 1)
            }
            Expr::Local(s) if fuel < 8 => match lookup(env, *s) {
                (Binding::Thunk(x, tenv) | Binding::Arg(x, tenv, _), _) => {
                    self.var_of(x, &tenv.clone(), primed, fuel + 1)
                }
                _ => None,
            },
            _ => None,
        }
    }

    fn guard(
        &mut self,
        e: &'p Expr,
        env: &Env<'p>,
        k: Option<&Cont<'_, 'p>>,
        act: &Act,
    ) -> R<bool> {
        let b = {
            let cx = self.cx();
            self.m.bool(e, env, &cx)?
        };
        if b { self.proceed(k, act) } else { Ok(true) }
    }

    fn proceed(&mut self, k: Option<&Cont<'_, 'p>>, act: &Act) -> R<bool> {
        match k {
            None => self.emit(act),
            Some(Cont::Exprs { xs, env, next }) => match xs.split_first() {
                None => self.proceed(*next, act),
                Some((x, rest)) => {
                    let node = Cont::Exprs {
                        xs: rest,
                        env: env.clone(),
                        next: *next,
                    };
                    self.go(x, env, Some(&node), act)
                }
            },
            Some(Cont::Pairs { items, next }) => match items.split_first() {
                None => self.proceed(*next, act),
                Some(((x, env), rest)) => {
                    let node = Cont::Pairs {
                        items: rest,
                        next: *next,
                    };
                    self.go(x, env, Some(&node), act)
                }
            },
        }
    }

    fn emit(&mut self, act: &Act) -> R<bool> {
        if self.witness {
            return (self.sink.emit)(Succ::WITNESS, act, &Known::NONE);
        }
        let Some(t) = Succ::complete(self.next) else {
            let missing: Vec<&str> = self
                .next
                .iter()
                .enumerate()
                .filter(|(_, v)| v.is_none())
                .map(|(j, _)| self.m.prog.vars[j].as_str())
                .collect();
            return Err(Fault::eval(format!(
                "Successor state is not completely specified by action {}. The following variables are not assigned: {}.",
                act.name,
                missing.join(", ")
            )));
        };
        let known = self.early.as_ref().unwrap_or(&Known::NONE);
        (self.sink.emit)(t, act, known)
    }

    /// Assigns `x'` to `v` for the rest of the conjuncts
    fn assign(&mut self, i: u32, v: Value, k: Option<&Cont<'_, 'p>>, act: &Act) -> R<bool> {
        self.next[i as usize] = Some(v);
        let asked = self.ask();
        let r = self.proceed(k, act);
        self.next[i as usize] = None;
        self.unask(asked);
        r
    }

    /// Asks what of the CONSTRAINT the variables now assigned decide, giving how many
    /// conjuncts held before, for [`Self::unask`]; once every variable is assigned the
    /// successor is emitted next, or not at all, so the rest is asked there
    fn ask(&mut self) -> Option<usize> {
        let known = self.early.as_mut()?;
        if known.decided.is_some() || self.next.iter().all(Option::is_some) {
            return None;
        }
        let held = known.held;
        early::ask(self.m, self.next, known);
        Some(held)
    }

    /// Forgets what [`Self::ask`] asked, as the variable it followed is unassigned
    fn unask(&mut self, asked: Option<usize>) {
        if let (Some(held), Some(known)) = (asked, self.early.as_mut()) {
            known.held = held;
            known.decided = None;
        }
    }

    fn go(&mut self, e: &'p Expr, env: &Env<'p>, k: Option<&Cont<'_, 'p>>, act: &Act) -> R<bool> {
        let r = self.step(e, env, k, act);
        if r.is_err() && self.failed_in.is_none() {
            self.failed_in = Some(act.name.clone());
        }
        r
    }

    fn step(&mut self, e: &'p Expr, env: &Env<'p>, k: Option<&Cont<'_, 'p>>, act: &Act) -> R<bool> {
        let _g = self.m.enter()?;
        // once Init or Next has assigned every variable TLC evaluates the rest as a Boolean
        // rather than walking its branches, so `x = 0 /\ (TRUE \/ TRUE)` generates one state
        // and a TLCSet in each of two later disjuncts runs once (with no variables TLC gives
        // no initial state at all)
        if !self.next.is_empty() && self.next.iter().all(Option::is_some) {
            return self.guard(e, env, k, act);
        }
        match e {
            Expr::And(xs) => {
                let act = act.fix();
                match xs.split_first() {
                    None => self.proceed(k, &act),
                    Some((x, rest)) => {
                        let node = Cont::Exprs {
                            xs: rest,
                            env: env.clone(),
                            next: k,
                        };
                        self.go(x, env, Some(&node), &act)
                    }
                }
            }
            Expr::Or(xs) => {
                for x in xs {
                    if !self.go(x, env, k, act)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            // TLC replaces a constant definition with the value it computed at startup, so
            // in an action it is that value, and what it prints is printed once
            Expr::Call(id, args) if args.is_empty() && self.m.prog.ops[*id as usize].kept => {
                self.guard(e, env, k, act)
            }
            Expr::Call(id, args) => self.call(*id, args, env, k, act),
            Expr::Local(s) => {
                let (b, frame) = lookup(env, *s);
                match b {
                    Binding::Thunk(x, tenv) | Binding::Arg(x, tenv, _) => {
                        let tenv = tenv.clone();
                        self.go(x, &tenv, k, act)
                    }
                    Binding::Let(d, ..) if d.params.is_empty() => {
                        let fenv = Some(frame.clone());
                        let act = act.enter(&d.name);
                        self.go(&d.body, &fenv, k, &act)
                    }
                    Binding::Op(Closure::Global(id))
                        if self.m.prog.ops[*id as usize].params.is_empty() =>
                    {
                        self.call(*id, &[], env, k, act)
                    }
                    _ => self.guard(e, env, k, act),
                }
            }
            Expr::CallLocal(s, args) => {
                let (b, frame) = lookup(env, *s);
                match b {
                    Binding::Op(Closure::Global(id)) => {
                        let id = *id;
                        self.call(id, args, env, k, act)
                    }
                    Binding::Op(Closure::Lambda(l, lenv)) => {
                        let lenv = lenv.clone();
                        let slots = self.lazy_args(args, None, env)?;
                        let fenv = push(&lenv, slots);
                        self.go(&l.body, &fenv, k, &act.fix())
                    }
                    Binding::Op(Closure::Let(d, f)) => {
                        let (d, f) = (*d, f.clone());
                        self.call_let(d, f, args, env, k, act)
                    }
                    Binding::Let(d, ..) if !d.params.is_empty() => {
                        let (d, f) = (*d, frame.clone());
                        self.call_let(d, f, args, env, k, act)
                    }
                    _ => self.guard(e, env, k, act),
                }
            }
            Expr::Let(g, body) => {
                let env = let_frame(g, env, LetFrom::Action);
                self.go(body, &env, k, act)
            }
            Expr::Quant(false, binds, body) => {
                let sets = {
                    let cx = self.cx();
                    self.m.bind_sets(binds, env, &cx)?
                };
                let act = if binds.iter().all(|b| self.m.prog.is_constant(&b.set, env)) {
                    act.clone()
                } else {
                    act.fix()
                };
                let m = self.m;
                let mut cont = true;
                m.each_binding(binds, &sets, env, &mut |env| {
                    cont = self.go(body, env, k, &act)?;
                    Ok(cont)
                })?;
                Ok(cont)
            }
            Expr::Quant(true, binds, body) => {
                let act = act.fix();
                let sets = {
                    let cx = self.cx();
                    self.m.bind_sets(binds, env, &cx)?
                };
                let mut items: Vec<(&'p Expr, Env<'p>)> = Vec::new();
                self.m.each_binding(binds, &sets, env, &mut |env| {
                    items.push((&**body, env.clone()));
                    Ok(true)
                })?;
                // TLC takes the first instance, then conses the others onto its list of
                // actions, so it walks them last first
                if items.len() > 2 {
                    items[1..].reverse();
                }
                let node = Cont::Pairs {
                    items: &items,
                    next: k,
                };
                self.proceed(Some(&node), &act)
            }
            Expr::If(c, a, b) => {
                let act = act.fix();
                let c = {
                    let cx = self.cx();
                    self.m.bool(c, env, &cx)?
                };
                self.go(if c { a } else { b }, env, k, &act)
            }
            Expr::Case(arms, other) => {
                let act = act.fix();
                for (p, x) in arms {
                    let c = {
                        let cx = self.cx();
                        self.m.bool(p, env, &cx)?
                    };
                    if c {
                        return self.go(x, env, k, &act);
                    }
                }
                match other {
                    Some(o) => self.go(o, env, k, &act),
                    None => Err(Fault::eval(
                        "Attempted to evaluate a CASE with no conditions true",
                    )),
                }
            }
            Expr::Implies(a, b) => {
                let act = act.fix();
                let c = {
                    let cx = self.cx();
                    self.m.bool(a, env, &cx)?
                };
                if c {
                    self.go(b, env, k, &act)
                } else {
                    self.proceed(k, &act)
                }
            }
            Expr::Eq(lhs, rhs) => {
                let act = act.fix();
                if let Some(i) = self.target(lhs, env) {
                    let v = {
                        let cx = self.cx();
                        self.m.eval(rhs, env, &cx)?.normalized()?
                    };
                    return self.assign(i, v, k, &act);
                }
                self.guard(e, env, k, &act)
            }
            Expr::In(lhs, set) => {
                let act = act.fix();
                if let Some(i) = self.target(lhs, env) {
                    // a union TLC keeps unbuilt is assigned in its own order, repeats and all
                    let lazy = {
                        let cx = self.cx();
                        crate::cup::members(self.m, set, env, &cx)?
                    };
                    if let Some(xs) = lazy {
                        for x in xs {
                            if !self.assign(i, x, k, &act)? {
                                return Ok(false);
                            }
                        }
                        return Ok(true);
                    }
                    let s = {
                        let cx = self.cx();
                        self.m.eval(set, env, &cx)?
                    };
                    // each member is made as it is assigned, so a limit stops the walk
                    let ms = Members::of(&s)?;
                    for j in 0..ms.len() {
                        if !self.assign(i, ms.get(j), k, &act)? {
                            return Ok(false);
                        }
                    }
                    return Ok(true);
                }
                self.guard(e, env, k, &act)
            }
            Expr::Unchanged(x) => {
                let act = act.fix();
                let mut parts = Vec::new();
                self.flatten_unchanged(x, env, &mut parts);
                self.unchanged(&parts, k, &act)
            }
            Expr::SquareAct(a, v) => {
                if !self.go(a, env, k, act)? {
                    return Ok(false);
                }
                let act = act.fix();
                let mut parts = Vec::new();
                self.flatten_unchanged(v, env, &mut parts);
                self.unchanged(&parts, k, &act)
            }
            Expr::AngleAct(..) => Err(Fault::unsupported("<<A>>_v as an action")),
            Expr::App(f, args) => match self.lambda_of(f, env, 0)? {
                Some((binds, body, fenv)) => {
                    let act = act.fix();
                    let env2 = {
                        let cx = self.cx();
                        self.m.fcn_frame(binds, &fenv, args, env, &cx)?
                    };
                    self.go(body, &env2, k, &act)
                }
                None => self.guard(e, env, k, act),
            },
            Expr::Lit(Value::Bool(b)) => {
                if *b {
                    self.proceed(k, act)
                } else {
                    Ok(true)
                }
            }
            Expr::Temporal(t, _) => Err(Fault::unsupported(format!(
                "the temporal formula {t:?} as an action"
            ))),
            _ => self.guard(e, env, k, &act.fix()),
        }
    }

    /// The bindings of an action operator's arguments: values lazily, as TLC substitutes
    /// them, so an argument may read primed variables later conjuncts assign
    fn lazy_args(
        &self,
        args: &'p [Expr],
        arities: Option<&[u32]>,
        env: &Env<'p>,
    ) -> R<Vec<Binding<'p>>> {
        let cx = self.cx();
        args.iter()
            .enumerate()
            .map(|(i, a)| {
                let k = arities.and_then(|ar| ar.get(i).copied()).unwrap_or(0);
                // a constant argument is evaluated once rather than at each use
                let defer = match self.m.prog.is_constant(a, env) {
                    true => Defer::FirstUse,
                    false => Defer::EachUse,
                };
                self.m.arg_binding(a, k, env, &cx, defer)
            })
            .collect()
    }

    /// The values of an action's constant arguments, which only label its steps, so one TLC
    /// would never evaluate leaves the label without them rather than fail the step, and one
    /// that prints, sets or draws leaves it without them rather than do so
    fn arg_values(&self, args: &'p [Expr], env: &Env<'p>) -> Option<List<Value>> {
        let cx = self.cx();
        let was = self.m.effects.replace(Effects::Label);
        let vals = args
            .iter()
            .map(|a| self.m.eval(a, env, &cx).ok())
            .collect::<Option<Vec<_>>>()
            .map(List::from);
        self.m.effects.set(was);
        vals
    }

    fn call_let(
        &mut self,
        d: &'p crate::ir::LetDef,
        frame: Rc<crate::eval::Frame<'p>>,
        args: &'p [Expr],
        env: &Env<'p>,
        k: Option<&Cont<'_, 'p>>,
        act: &Act,
    ) -> R<bool> {
        let mut act = act.enter(&d.name);
        if !args.iter().all(|a| self.m.prog.is_constant(a, env)) {
            act = act.fix();
        } else if !act.fixed {
            act.args = self.arg_values(args, env);
        }
        let slots = self.lazy_args(args, Some(&d.params), env)?;
        let fenv = push(&Some(frame), slots);
        self.go(&d.body, &fenv, k, &act)
    }

    fn call(
        &mut self,
        id: OpId,
        args: &'p [Expr],
        env: &Env<'p>,
        k: Option<&Cont<'_, 'p>>,
        act: &Act,
    ) -> R<bool> {
        let op = &self.m.prog.ops[id as usize];
        let mut act = act.enter(&op.name);
        if op.params.is_empty() {
            return self.go(&op.body, &None, k, &act);
        }
        if args.len() != op.params.len() {
            return Err(Fault::unsupported(format!(
                "{} applied to {} arguments",
                op.name,
                args.len()
            )));
        }
        if !args.iter().all(|a| self.m.prog.is_constant(a, env)) {
            act = act.fix();
        } else if !act.fixed {
            act.args = self.arg_values(args, env);
        }
        let slots = self.lazy_args(args, Some(&op.params), env)?;
        let fenv = push(&None, slots);
        self.go(&op.body, &fenv, k, &act)
    }

    /// The parts of `UNCHANGED x` in order, through tuples and definitions: each variable,
    /// and each other expression, which is compared as `e' = e`
    fn flatten_unchanged(&self, x: &'p Expr, env: &Env<'p>, out: &mut Vec<Same<'p>>) {
        match x {
            Expr::Var(i) => out.push(Same::Var(*i)),
            Expr::Tuple(xs) => {
                for y in xs {
                    self.flatten_unchanged(y, env, out);
                }
            }
            Expr::Call(id, args) if args.is_empty() => {
                let op = &self.m.prog.ops[*id as usize];
                if op.params.is_empty() {
                    self.flatten_unchanged(&op.body, &None, out);
                } else {
                    out.push(Same::Expr(x, env.clone()));
                }
            }
            Expr::Local(s) => {
                let (b, frame) = lookup(env, *s);
                match b {
                    Binding::Let(d, ..) if d.params.is_empty() => {
                        self.flatten_unchanged(&d.body, &Some(frame.clone()), out);
                    }
                    Binding::Thunk(y, tenv) | Binding::Arg(y, tenv, _) => {
                        self.flatten_unchanged(y, tenv, out)
                    }
                    _ => out.push(Same::Expr(x, env.clone())),
                }
            }
            _ => out.push(Same::Expr(x, env.clone())),
        }
    }

    /// Takes each part of an `UNCHANGED` in order, as TLC does: an unassigned variable is
    /// assigned its value, an assigned one compared, and an expression compared with its
    /// primed value, which reads only the variables assigned before it
    fn unchanged(&mut self, parts: &[Same<'p>], k: Option<&Cont<'_, 'p>>, act: &Act) -> R<bool> {
        let Some((part, more)) = parts.split_first() else {
            return self.proceed(k, act);
        };
        match part {
            Same::Expr(x, env) => {
                let same = {
                    let cx = self.cx();
                    let now = self.m.eval(x, env, &cx)?;
                    let pcx = Ctx {
                        cur: cx.next,
                        next: St::None,
                        primed: true,
                    };
                    let then = self.m.eval(x, env, &pcx)?;
                    value::eq(&now, &then)?
                };
                if same {
                    self.unchanged(more, k, act)
                } else {
                    Ok(true)
                }
            }
            &Same::Var(i) => match &self.next[i as usize] {
                None => {
                    self.next[i as usize] = Some(self.s[i as usize].clone());
                    let asked = self.ask();
                    let r = self.unchanged(more, k, act);
                    self.next[i as usize] = None;
                    self.unask(asked);
                    r
                }
                Some(v) => {
                    if value::eq(v, &self.s[i as usize])? {
                        self.unchanged(more, k, act)
                    } else {
                        Ok(true)
                    }
                }
            },
        }
    }
}
