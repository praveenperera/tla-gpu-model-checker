//! `v' \in S` as TLC enumerates `S`: it evaluates `S` once, then walks the enumerator of the
//! value it got. A set it builds (a SetEnumValue or IntervalValue) yields its members
//! sorted, each once. A union it leaves unbuilt (a SetCupValue) yields its operands'
//! members in turn, repeats kept, and each repeat is one more successor. A filter,
//! difference or intersection of an unbuilt union keeps its repeats too.
//!
//! The value the generator stages for `S` keeps none of that, so `Gen::held` evaluates `S`
//! once, operand by operand, and carries how TLC holds each part with the value it staged.
//! It never evaluates an operand twice: a second evaluation would rerun its effects and
//! read registers another operand has since written

use super::{Cx, Env, Gen, V};
use crate::cv::{CV, R};
use crate::stage::{Bind, bind, lookup};
use warpspec_syntax::lower::{Ast, Bound};

/// The nesting of definitions `Gen::set_form` and `Gen::shapes` look through before they
/// stop and call a set's form unknown
const MAX_FORM_DEPTH: u32 = 64;

/// How TLC holds a set, as far as the spec's text decides it (`Gen::set_form`)
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum SetForm {
    /// A SetEnumValue or IntervalValue (Tool.java's `Reducible`), enumerated sorted, each
    /// member once
    Built,
    /// A set TLC never builds to enumerate it, such as a set of tuples or a union with one
    Lazy,
    /// Either, as only the run decides, such as a variable's set
    Unknown,
}

/// A set TLC evaluated once, held as TLC holds it, which decides the order its enumerator
/// meets the members in and whether one repeats
#[derive(Clone, Debug)]
enum Held {
    /// A SetEnumValue or IntervalValue: sorted, each member once, and put before the other
    /// operand of a union that is not one (Tool.java OPCODE_cup, `val2.cup(val1)`)
    Built(V),
    /// A set TLC holds unbuilt whose enumerator meets each member once, such as a set of
    /// tuples, in value order
    Lazy(V),
    /// A set TLC holds unbuilt whose enumerator may meet a member more than once: a
    /// SetCupValue, or a filter, difference or intersection of one. Its members in the order
    /// the enumerator meets them, each with the condition that it meets it there
    Listed(Vec<(CV, V)>),
    /// A set whose class only the run decides, such as a variable's: TLC meets a member of
    /// such a set once, whatever its class, but where it goes in a union is not known
    Unknown(V),
}

/// One branch `Gen::held` leaves: the branch, and the set it holds there, or None where
/// evaluating the set ended the branch at TLC's error
type Walked = (Cx, Option<Held>);

impl<'a> Gen<'a> {
    /// `v' \in rhs`, one branch per member TLC's enumerator yields, in its order
    pub(super) fn assign_member(&self, br: Cx, v: &str, env: &Env<'a>, rhs: &'a Ast) -> R<Vec<Cx>> {
        let mut out = Vec::new();
        for (b, held) in self.held(br, env, rhs)? {
            match held {
                None => out.push(b),
                Some(Held::Listed(ms)) => out.extend(self.assign_listed(b, v, ms)?),
                Some(Held::Built(s)) => out.extend(self.assign_value(b, v, s, true)?),
                Some(Held::Lazy(s) | Held::Unknown(s)) => {
                    out.extend(self.assign_value(b, v, s, false)?)
                }
            }
        }
        Ok(out)
    }

    /// `v' \in s` for a staged set `s` TLC meets each member of once: in value order, which
    /// is TLC's order for a set it built (`built`) and for a set of tuples, functions,
    /// records or subsets
    fn assign_value(&self, mut b0: Cx, v: &str, s: V, built: bool) -> R<Vec<Cx>> {
        if let V::H(h) = &s {
            return self.assign_h_member(b0, v, h);
        }
        let mark = (b0.checks.len(), b0.err_at.len());
        if let Some(out) = self.pick_sparse(&mut b0, v, &s)? {
            return Ok(out);
        }
        let mut dom = match self.domain_of(&mut b0, &s) {
            Ok(d) => d,
            Err(m) => {
                self.fail_branch(&mut b0, mark, m)?;
                return Ok(vec![b0]);
            }
        };
        // a search for a witness meets the members in TLC's order
        if built && b0.witness {
            dom = Self::tlc_sorted(dom);
        }
        self.assign_listed(b0, v, dom)
    }

    /// `v' \in S` for the members `dom` of `S` in the order TLC's enumerator yields them,
    /// each with the condition that it yields it there
    fn assign_listed(&self, b0: Cx, v: &str, dom: Vec<(CV, V)>) -> R<Vec<Cx>> {
        // as for an \E, an empty set keeps the errors raised computing it
        if dom.is_empty() {
            return Ok(self.guard(b0, V::C(CV::Bool(false)))?.into_iter().collect());
        }
        let mut out = Vec::new();
        for (x, g) in dom {
            let Some(mut b) = self.guard(b0.clone(), g)? else {
                continue;
            };
            b.label.push(format!("{v}'={x}"));
            b.assigns.insert(v.to_string(), V::C(x));
            out.push(b);
        }
        Ok(out)
    }

    /// The set `s` evaluated once in branch `br`, held as TLC holds it: one branch for each
    /// arm an IF whose condition only the run decides may take. A part of `s` whose
    /// enumeration its staged value cannot give is walked by its parts, each evaluated once
    /// in TLC's order; any other part is evaluated as a whole
    fn held(&self, br: Cx, env: &Env<'a>, s: &'a Ast) -> R<Vec<Walked>> {
        if !self.shapes(env, s, 0) {
            return self.held_whole(br, env, s).map(|w| vec![w]);
        }
        match s {
            Ast::Bin(op @ ("\\cup" | "\\cap"), a, b) => {
                let mut out = Vec::new();
                for (cx, x) in self.held(br, env, a)? {
                    let Some(x) = x else {
                        out.push((cx, None));
                        continue;
                    };
                    for (mut cx, y) in self.held(cx, env, b)? {
                        let Some(y) = y else {
                            out.push((cx, None));
                            continue;
                        };
                        let mark = (cx.checks.len(), cx.err_at.len());
                        let r = if *op == "\\cup" {
                            self.held_cup(&mut cx, x.clone(), y)
                        } else {
                            self.held_cap(&mut cx, x.clone(), y)
                        };
                        out.push(self.settle(cx, mark, r)?);
                    }
                }
                Ok(out)
            }
            Ast::Bin("\\", a, b) => {
                let mut out = Vec::new();
                for (mut cx, x) in self.held(br, env, a)? {
                    let Some(x) = x else {
                        out.push((cx, None));
                        continue;
                    };
                    let Some(y) = self.ev_branch(&mut cx, env, b)? else {
                        out.push((cx, None));
                        continue;
                    };
                    let mark = (cx.checks.len(), cx.err_at.len());
                    let r = self.held_diff(&mut cx, x, y);
                    out.push(self.settle(cx, mark, r)?);
                }
                Ok(out)
            }
            Ast::SetFilter(bound, pred) => {
                let mut out = Vec::new();
                for (mut cx, x) in self.held(br, env, &bound.set)? {
                    let Some(x) = x else {
                        out.push((cx, None));
                        continue;
                    };
                    let mark = (cx.checks.len(), cx.err_at.len());
                    let r = self.held_filter(&mut cx, env, bound, pred, x);
                    out.push(self.settle(cx, mark, r)?);
                }
                Ok(out)
            }
            Ast::If(c, a, b) => self.held_if(br, env, c, a, b),
            Ast::Let(defs, body) => self.held(br, &self.bind_let(env, defs), body),
            Ast::Apply(n, args) => {
                let Some((body, e2)) = self.called(env, n, args) else {
                    return Err(format!("{n}: no operator body to enumerate a union through"));
                };
                self.nested(n, || {
                    self.rt.enter(n);
                    let r = self.held_scoped(br, &e2, body);
                    self.rt.leave();
                    r
                })
            }
            // TLC evaluates a definition, LET or argument once and shares the value between
            // its uses, so one that compares, counts or fingerprints it builds the union for
            // the others (SetCupValue.convertAndCache)
            Ast::Ident(n) => Err(format!(
                "a union TLC may leave unbuilt, named by {n}, whose uses share it: TLC enumerates it left operand first with repeats until a use compares or counts it, and sorted, each member once, after"
            )),
            _ => Err(
                "a union TLC may leave unbuilt, inside an expression whose enumeration warpspec does not follow"
                    .into(),
            ),
        }
    }

    /// `held` of an operator's body `s`, with the branch's fresh variables narrowed to the
    /// body's scope as `Gen::ev` narrows them, and restored in every branch it leaves
    fn held_scoped(&self, mut br: Cx, env: &Env<'a>, s: &'a Ast) -> R<Vec<Walked>> {
        if br.fresh.is_none() {
            return self.held(br, env, s);
        }
        let was = br.fresh.clone();
        br.fresh = self.narrowed(&was, s);
        let mut out = self.held(br, env, s)?;
        for (cx, _) in &mut out {
            cx.fresh = was.clone();
        }
        Ok(out)
    }

    /// The set `s`, which holds no part whose enumeration its staged value cannot give,
    /// evaluated as a whole
    fn held_whole(&self, mut br: Cx, env: &Env<'a>, s: &'a Ast) -> R<Walked> {
        let Some(v) = self.ev_branch(&mut br, env, s)? else {
            return Ok((br, None));
        };
        let held = match self.set_form(env, s) {
            SetForm::Built => Held::Built(v),
            SetForm::Lazy => Held::Lazy(v),
            SetForm::Unknown => Held::Unknown(v),
        };
        Ok((br, Some(held)))
    }

    /// IF `c` THEN `a` ELSE `b` as a set: the condition evaluated once, then the arm it
    /// takes, one branch for each where only the run decides it
    fn held_if(&self, br: Cx, env: &Env<'a>, c: &'a Ast, a: &'a Ast, b: &'a Ast) -> R<Vec<Walked>> {
        let mut b0 = br;
        let outer = std::mem::replace(&mut b0.used_prime, false);
        let (cv, seen) = self.ev_watching(&mut b0, env, c)?;
        let Some(cv) = cv else {
            b0.used_prime |= outer;
            return Ok(vec![(b0, None)]);
        };
        if let V::C(CV::Bool(_)) = cv {
            self.raise_folded_cuts(&mut b0, &seen);
        }
        match cv {
            V::C(CV::Bool(true)) => {
                b0.used_prime |= outer;
                self.held(b0, env, a)
            }
            V::C(CV::Bool(false)) => {
                b0.used_prime |= outer;
                self.held(b0, env, b)
            }
            _ => {
                let mut out = Vec::new();
                let used = b0.used_prime;
                if let Some(mut x) = self.guard(b0.clone(), cv.clone())? {
                    x.used_prime = used || outer;
                    out.extend(self.held(x, env, a)?);
                }
                let mut b1 = b0;
                let ncv = self.not(&mut b1, cv)?;
                b1.used_prime = used;
                if let Some(mut y) = self.guard(b1, ncv)? {
                    y.used_prime = used || outer;
                    out.extend(self.held(y, env, b)?);
                }
                Ok(out)
            }
        }
    }

    /// The result `r` of combining sets in branch `cx`, which staged since `mark`; TLC's
    /// error there ends the branch (`fail_branch`)
    fn settle(&self, mut cx: Cx, mark: (usize, usize), r: R<Held>) -> R<Walked> {
        match r {
            Ok(h) => Ok((cx, Some(h))),
            Err(m) => {
                self.fail_branch(&mut cx, mark, m)?;
                Ok((cx, None))
            }
        }
    }

    /// The members of `h` in the order TLC's enumerator yields them
    fn members_of(&self, cx: &mut Cx, h: Held) -> R<Vec<(CV, V)>> {
        match h {
            Held::Built(v) => Ok(Self::tlc_sorted(self.domain_of(cx, &v)?)),
            Held::Lazy(v) => self.domain_of(cx, &v),
            Held::Listed(ms) => Ok(ms),
            Held::Unknown(_) => {
                Err("listing a set whose class only the run decides, in TLC's order".into())
            }
        }
    }

    /// The staged value of `h`
    fn value(&self, cx: &mut Cx, h: Held) -> R<V> {
        match h {
            Held::Built(v) | Held::Lazy(v) | Held::Unknown(v) => Ok(v),
            Held::Listed(ms) => self.members_set(cx, ms),
        }
    }

    /// The set of the members `ms`, each in it where its condition holds
    fn members_set(&self, cx: &mut Cx, ms: Vec<(CV, V)>) -> R<V> {
        if ms.iter().all(|(_, g)| matches!(g, V::C(CV::Bool(_)))) {
            return Ok(V::C(CV::set(
                ms.into_iter()
                    .filter(|(_, g)| matches!(g, V::C(CV::Bool(true))))
                    .map(|(x, _)| x)
                    .collect(),
            )));
        }
        self.dom_to_set(cx, ms)
    }

    /// `x \cup y` as Tool.java OPCODE_cup holds it: built when both are built, else a
    /// SetCupValue that meets a built operand's members first and keeps repeats
    fn held_cup(&self, cx: &mut Cx, x: Held, y: Held) -> R<Held> {
        use Held::{Built, Unknown};
        Ok(match (x, y) {
            (Built(a), Built(b)) => Built(self.set_op(cx, "\\cup", a, b)?),
            // TLC meets each member once, whatever the class, but where it goes depends on it
            (a @ (Built(_) | Unknown(_)), b @ (Built(_) | Unknown(_))) => {
                if cx.witness {
                    return Err(
                        "a union of a set TLC may hold built or unbuilt, which only the run decides, in a search for a witness: TLC meets a built union's members sorted and an unbuilt one's left operand first"
                            .into(),
                    );
                }
                let (a, b) = (self.value(cx, a)?, self.value(cx, b)?);
                Unknown(self.set_op(cx, "\\cup", a, b)?)
            }
            (Unknown(_), _) | (_, Unknown(_)) => {
                return Err(
                    "a union of a set TLC holds unbuilt and a set whose class only the run decides: TLC meets a built operand's members first and an unbuilt one's after, repeats kept"
                        .into(),
                );
            }
            (a @ Built(_), b) | (b, a @ Built(_)) => {
                let mut ms = self.members_of(cx, a)?;
                ms.extend(self.members_of(cx, b)?);
                Held::Listed(ms)
            }
            (a, b) => {
                let mut ms = self.members_of(cx, a)?;
                ms.extend(self.members_of(cx, b)?);
                Held::Listed(ms)
            }
        })
    }

    /// `x \cap y` as Tool.java OPCODE_cap holds it: built when either is built, else a
    /// SetCapValue that meets the members of `x` that are in `y`, repeats kept
    fn held_cap(&self, cx: &mut Cx, x: Held, y: Held) -> R<Held> {
        use Held::{Built, Listed, Unknown};
        Ok(match (x, y) {
            (Built(a), b) | (b, Built(a)) => {
                let b = self.value(cx, b)?;
                Built(self.set_op(cx, "\\cap", a, b)?)
            }
            (Listed(_), Unknown(_)) => {
                return Err(
                    "an intersection of a union TLC holds unbuilt and a set whose class only the run decides: TLC meets the union's repeats only where the other set is unbuilt"
                        .into(),
                );
            }
            (a @ Unknown(_), b) | (a, b @ Unknown(_)) => {
                let (a, b) = (self.value(cx, a)?, self.value(cx, b)?);
                Unknown(self.set_op(cx, "\\cap", a, b)?)
            }
            (a, b) => {
                let b = self.value(cx, b)?;
                let mut ms = Vec::new();
                for (m, g) in self.members_of(cx, a)? {
                    let hit = self.mem(cx, &V::C(m.clone()), &b)?;
                    let g = self.and(cx, g, hit)?;
                    if !matches!(g, V::C(CV::Bool(false))) {
                        ms.push((m, g));
                    }
                }
                Listed(ms)
            }
        })
    }

    /// `x \ y` as Tool.java OPCODE_setdiff holds it: built when `x` is, else a SetDiffValue
    /// that meets the members of `x` outside `y`, repeats kept
    fn held_diff(&self, cx: &mut Cx, x: Held, y: V) -> R<Held> {
        Ok(match x {
            Held::Built(a) => Held::Built(self.set_op(cx, "\\", a, y)?),
            Held::Lazy(a) => Held::Lazy(self.set_op(cx, "\\", a, y)?),
            Held::Unknown(a) => Held::Unknown(self.set_op(cx, "\\", a, y)?),
            Held::Listed(ms) => {
                let mut out = Vec::new();
                for (m, g) in ms {
                    let hit = self.mem(cx, &V::C(m.clone()), &y)?;
                    let miss = self.not(cx, hit)?;
                    let g = self.and(cx, g, miss)?;
                    if !matches!(g, V::C(CV::Bool(false))) {
                        out.push((m, g));
                    }
                }
                Held::Listed(out)
            }
        })
    }

    /// `{bound \in x : pred}` as Tool.java OPCODE_sso holds it: built when `x` is, else a
    /// SetPredValue that tests each member its set's enumerator meets, repeats kept
    fn held_filter(
        &self,
        cx: &mut Cx,
        env: &Env<'a>,
        bound: &'a Bound,
        pred: &'a Ast,
        x: Held,
    ) -> R<Held> {
        let built = matches!(x, Held::Built(_));
        let unknown = matches!(x, Held::Unknown(_));
        let ms = match x {
            Held::Unknown(v) => self.domain_of(cx, &v)?,
            x => self.members_of(cx, x)?,
        };
        let mut kept = Vec::new();
        for (m, g) in ms {
            let env2 = self.bound_to(env, bound, &m)?;
            let Some(p) = self.member_ev(cx, &env2, &g, pred)? else {
                continue;
            };
            let g = self.and(cx, g, p)?;
            if !matches!(g, V::C(CV::Bool(false))) {
                kept.push((m, g));
            }
        }
        Ok(match (built, unknown) {
            (true, _) => Held::Built(self.members_set(cx, kept)?),
            (_, true) => Held::Unknown(self.members_set(cx, kept)?),
            _ => Held::Listed(kept),
        })
    }

    /// `env` with the names of `bound` bound to the member `m`, taken apart for a tuple
    fn bound_to(&self, env: &Env<'a>, bound: &'a Bound, m: &CV) -> R<Env<'a>> {
        if !bound.tuple {
            return Ok(bind(env, &bound.names[0], Bind::Val(V::C(m.clone()))));
        }
        match m {
            CV::Tup(xs) if xs.len() == bound.names.len() => {
                let mut e2 = env.clone();
                for (n, x) in bound.names.iter().zip(xs) {
                    e2 = bind(&e2, n, Bind::Val(V::C(x.clone())));
                }
                Ok(e2)
            }
            _ => Err(crate::cv::eval_error(format!(
                "Attempted to check if the value:\n{m}\nis an element of a set of {}-tuples.",
                bound.names.len()
            ))),
        }
    }

    /// Whether TLC's enumeration of the set `s` may differ from its staged value's members in
    /// value order, each once: `s` holds a union TLC may leave unbuilt where its enumerator
    /// reaches it, through definitions, calls, LETs, IFs, filters, differences and
    /// intersections. Such a set is walked by its parts (`held`)
    fn shapes(&self, env: &Env<'a>, s: &'a Ast, depth: u32) -> bool {
        // a set TLC builds meets its members sorted, each once, whatever its parts
        if depth > MAX_FORM_DEPTH || self.set_form_at(env, s, depth) == SetForm::Built {
            return false;
        }
        let d = depth + 1;
        match s {
            Ast::Bin("\\cup", ..) => true,
            Ast::Bin("\\cap", a, b) => self.shapes(env, a, d) || self.shapes(env, b, d),
            Ast::Bin("\\", a, _) => self.shapes(env, a, d),
            Ast::SetFilter(bound, _) => self.shapes(env, &bound.set, d),
            Ast::If(_, a, b) => self.shapes(env, a, d) || self.shapes(env, b, d),
            Ast::Case(arms, other) => {
                arms.iter().any(|(_, x)| self.shapes(env, x, d))
                    || other.as_ref().is_some_and(|o| self.shapes(env, o, d))
            }
            Ast::Let(defs, body) => self.shapes(&self.bind_let(env, defs), body, d),
            Ast::Ident(n) => match lookup(env, n) {
                Some(Bind::Lazy(a, e2)) => self.shapes(&e2.clone(), a, d),
                Some(_) => false,
                None if self.is_var(n) => false,
                None => self
                    .spec_def(n)
                    .is_some_and(|def| self.shapes(&None, &def.body, d)),
            },
            Ast::Apply(n, args) => match self.called(env, n, args) {
                Some((body, e2)) => self.shapes(&e2, body, d),
                None => false,
            },
            _ => false,
        }
    }

    /// The body of the user operator call `n(args)` and the scope it sees, where it is no
    /// recursive operator, whose calls take their arguments as values
    fn called(&self, env: &Env<'a>, n: &str, args: &'a [Ast]) -> Option<(&'a Ast, Env<'a>)> {
        if self.is_recursive_name(env, n) {
            return None;
        }
        self.user_call(env, n, args).ok().flatten()
    }

    /// How TLC holds the set `s` when it enumerates it (Tool.java eval): a set written out
    /// or mapped, a range, a filter of one of those, and the union, intersection or
    /// difference OPCODE_cup, OPCODE_cap and OPCODE_setdiff reduce from them are built
    /// (SetEnumValue or IntervalValue, which enumerate sorted). A union with an operand that
    /// is no such set stays a SetCupValue, and a set of tuples, functions, records or subsets
    /// stays lazy. A call, LET or IF holds what its body or arm does, and a variable's or
    /// bound name's set is known only at run time
    pub(super) fn set_form(&self, env: &Env<'a>, s: &'a Ast) -> SetForm {
        self.set_form_at(env, s, 0)
    }

    fn set_form_at(&self, env: &Env<'a>, s: &'a Ast, depth: u32) -> SetForm {
        use SetForm::{Built, Lazy, Unknown};
        if depth > MAX_FORM_DEPTH {
            return Unknown;
        }
        let d = depth + 1;
        match s {
            Ast::SetEnum(_) | Ast::SetMap(..) | Ast::Bin("..", ..) => Built,
            Ast::SetFilter(b, _) => self.set_form_at(env, &b.set, d),
            Ast::Product(_) | Ast::FuncSet(..) | Ast::RecordSet(_) | Ast::Prefix("SUBSET", _) => {
                Lazy
            }
            Ast::Bin("\\cup", a, b) => {
                match (self.set_form_at(env, a, d), self.set_form_at(env, b, d)) {
                    (Built, Built) => Built,
                    (Lazy, _) | (_, Lazy) => Lazy,
                    _ => Unknown,
                }
            }
            Ast::Bin("\\cap", a, b) => {
                match (self.set_form_at(env, a, d), self.set_form_at(env, b, d)) {
                    (Built, _) | (_, Built) => Built,
                    (Lazy, Lazy) => Lazy,
                    _ => Unknown,
                }
            }
            Ast::Bin("\\", a, _) => self.set_form_at(env, a, d),
            Ast::If(_, a, b) => match (self.set_form_at(env, a, d), self.set_form_at(env, b, d)) {
                (x, y) if x == y => x,
                _ => Unknown,
            },
            Ast::Let(defs, body) => self.set_form_at(&self.bind_let(env, defs), body, d),
            Ast::Apply(n, args) => match self.called(env, n, args) {
                Some((body, e2)) => self.set_form_at(&e2, body, d),
                None => Unknown,
            },
            Ast::Ident(n) => match lookup(env, n) {
                Some(Bind::Lazy(a, e2)) => self.set_form_at(&e2.clone(), a, d),
                Some(_) => Unknown,
                None if self.is_var(n) => Unknown,
                // a cfg set is a SetEnumValue
                None if matches!(self.consts.get(n), Some(CV::Set(_))) => Built,
                None => self
                    .spec_def(n)
                    .map_or(Unknown, |def| self.set_form_at(&None, &def.body, d)),
            },
            _ => Unknown,
        }
    }
}
