//! Folds over a runtime set: recursion that takes one element off its set argument per call
//!
//! `ReduceSet` and the folds written like it recurse on a set, taking off the element TLC's
//! CHOOSE picks first and combining it with the fold of the rest:
//!
//! ```tla
//! f[s \in SUBSET S] == IF s = {} THEN base ELSE LET x == CHOOSE x \in s : TRUE IN step(x, f[s \ {x}])
//! ```
//!
//! Called on a set known only at run time, staging would follow every subset the argument
//! may shrink through, which is exponential in the members it may hold. The calls TLC makes
//! on a set `{x1, ..., xn}`, listed in CHOOSE's order, are `f[{x1..xn}]`, `f[{x2..xn}]`, down
//! to `f[{}]`, so its value is `step(x1, step(x2, ... step(xn, base)))`. That is staged once
//! per member the set may hold, last first, each step taken where the set holds its member.
//! The steps run innermost first, as TLC evaluates them, so an error or 32-bit overflow is
//! met on the same partial result TLC meets it on. Only a scalar accumulator, such as an
//! integer sum, is folded this way; the runtime recursion loops (`rec`) are tried first and
//! take the sequences and sets that `\o`, `\cup` and `Append` build

use super::*;

/// The most members a folded set may hold: each stages the step once
const MAX_FOLD_MEMBERS: usize = 1 << 12;

/// The name the fold binds the recursive call's value to in the step
const FOLD_ACC: &str = "fold!acc";

/// A recursive operator's body as a fold over its set parameter
struct Fold<'a> {
    /// The value at the empty set
    base: &'a Ast,
    /// The name the CHOOSE's element is bound to in `step`
    elem: &'a str,
    /// The bound `CHOOSE elem \in s : TRUE` ranges over
    bound: &'a Bound,
    /// The step, each recursive call `f[s \ {elem}]` replaced by [`FOLD_ACC`]
    step: &'static Ast,
}

impl<'a> Gen<'a> {
    /// `n(arg)` for a recursive operator `op` whose body folds over its one set parameter,
    /// with `arg` a set known only at run time; None for any other call, which recursion
    /// stages as before
    pub(super) fn fold_set(&self, cx: &mut Cx, op: &Bind<'a>, n: &str, args: &[V]) -> R<Option<V>> {
        let ([arg], Bind::Op([p], _, body, scope)) = (args, op) else {
            return Ok(None);
        };
        if is_const(arg) || !surely_set(arg) {
            return Ok(None);
        }
        let (s, domain, body) = peel_function(p, body);
        let Some(fold) = self.fold_shape(n, s, body) else {
            return Ok(None);
        };
        // a function's argument outside its domain is TLC's error; the domain is a SUBSET,
        // so the smaller sets the recursion passes on stay in it
        if let Some(domain) = domain {
            let env = bind(scope, p, Bind::Val(arg.clone()));
            match self.ev(cx, &env, domain)? {
                V::C(CV::Bool(true)) => {}
                V::C(_) => return Ok(None),
                inside => self.check(cx, bv(&inside)?, Kind::Error),
            }
        }
        // the members in CHOOSE's order, each with whether the set holds it
        let env = bind(scope, s, Bind::Val(arg.clone()));
        let members = self.search_bindings(cx, &env, std::slice::from_ref(fold.bound))?;
        if members.len() > MAX_FOLD_MEMBERS {
            return Ok(None);
        }
        // the base is reached on every set, at the end of the chain of calls
        let base_env = bind(scope, s, Bind::Val(V::C(CV::Set(vec![]))));
        let mut acc = self.ev(cx, &base_env, fold.base)?;
        // each partial value is chosen by whether the set holds its member, which is one
        // value for a scalar but not for a sequence or set that grows per member, whose
        // folds the runtime loops type
        if !is_scalar(&acc) {
            return Ok(None);
        }
        for (e2, held, _) in members.into_iter().rev() {
            if matches!(held, V::C(CV::Bool(false))) {
                continue;
            }
            let Some(Bind::Val(x)) = lookup(&e2, &fold.bound.names[0]) else {
                unreachable!()
            };
            let step_env = bind(scope, fold.elem, Bind::Val(x.clone()));
            let step_env = bind(&step_env, FOLD_ACC, Bind::Val(acc.clone()));
            // a step that fails where its member is held is TLC's error there
            acc = match self.ev_reached(cx, &step_env, &held, true, fold.step)? {
                Some(v) => self.select(cx, &held, v, acc)?,
                None => acc,
            };
        }
        Ok(Some(acc))
    }

    /// The fold `body` of operator `n` with set parameter `s` is, if it is one: `IF s = {}
    /// THEN base ELSE LET x == CHOOSE x \in s : TRUE IN step` (or the test negated, its arms
    /// swapped), where `step` names `s` and `n` only in calls `n(s \ {x})`
    fn fold_shape(&self, n: &str, s: &str, body: &'a Ast) -> Option<Fold<'a>> {
        let (base, elem, bound, inner) = fold_parts(n, s, body)?;
        // the step is rebuilt once per operator body, so the staged code it memoizes by
        // address is shared between calls
        let key = (body as *const Ast as usize, n.to_string(), s.to_string());
        let cached = self.folds.borrow().get(&key).copied();
        let step = match cached {
            Some(step) => step,
            None => {
                let step = fold_step(n, s, elem, inner);
                self.folds.borrow_mut().insert(key, step);
                step
            }
        }?;
        Some(Fold {
            base,
            elem,
            bound,
            step,
        })
    }
}

/// A recursive function `f[s \in SUBSET S] == e` lowers to `f!app($arg) == CASE $arg \in
/// SUBSET S -> LET s == $arg IN e`: its bound name, the domain test, and `e`. Any other body
/// is its own, with the parameter `p` as the bound name and no domain test
fn peel_function<'a>(p: &'a str, body: &'a Ast) -> (&'a str, Option<&'a Ast>, &'a Ast) {
    if let Ast::Case(arms, None) = body
        && let [(test, Ast::Let(defs, e))] = arms.as_slice()
        && let [d] = defs.as_slice()
        && d.params.is_empty()
        && matches!(&d.body, Ast::Ident(a) if a == p)
    {
        let member = match test {
            Ast::And(xs) if xs.len() == 1 => &xs[0],
            t => t,
        };
        if let Ast::Bin("\\in", x, dom) = member
            && matches!(&**x, Ast::Ident(a) if a == p)
            && matches!(&**dom, Ast::Prefix("SUBSET", _))
        {
            return (d.name.as_str(), Some(test), e);
        }
    }
    (p, None, body)
}

/// The step of each fold recognized so far, by the operator body, the operator and its
/// parameter; None for a body that is no fold
pub type Folds = RefCell<HashMap<(usize, String, String), Option<&'static Ast>>>;

/// The parts of a fold `IF s = {} THEN base ELSE LET x == CHOOSE x \in s : TRUE IN step`
/// (or the test negated, its arms swapped): its base, element name, CHOOSE bound and step
fn fold_parts<'a>(
    n: &str,
    s: &str,
    body: &'a Ast,
) -> Option<(&'a Ast, &'a str, &'a Bound, &'a Ast)> {
    let Ast::If(c, a, b) = body else {
        return None;
    };
    let empty = |x: &Ast| matches!(x, Ast::SetEnum(xs) if xs.is_empty());
    let is_s = |x: &Ast| matches!(x, Ast::Ident(y) if y == s);
    let (base, rest) = match &**c {
        Ast::Bin("=", l, r) if is_s(l) && empty(r) || empty(l) && is_s(r) => (&**a, &**b),
        Ast::Bin("/=" | "#", l, r) if is_s(l) && empty(r) || empty(l) && is_s(r) => (&**b, &**a),
        _ => return None,
    };
    if mentions(base, n) {
        return None;
    }
    let Ast::Let(defs, inner) = rest else {
        return None;
    };
    let [d] = defs.as_slice() else {
        return None;
    };
    let Ast::Choose(bound, pred) = &d.body else {
        return None;
    };
    if !d.params.is_empty()
        || bound.tuple
        || bound.names.len() != 1
        || !is_s(&bound.set)
        || !matches!(&**pred, Ast::Bool(true))
    {
        return None;
    }
    Some((base, d.name.as_str(), &**bound, &**inner))
}

/// The step `inner` of a fold, each recursive call replaced by [`FOLD_ACC`]; None unless the
/// step reads the set only through the recursive call, whose value is the fold of the
/// members after the element
fn fold_step(n: &str, s: &str, elem: &str, inner: &Ast) -> Option<&'static Ast> {
    let (mut calls, mut ok) = (0, true);
    let step = replace_calls(inner, n, s, elem, &mut calls, &mut ok);
    if !ok || calls == 0 || mentions(&step, s) || mentions(&step, n) {
        return None;
    }
    Some(leak(step))
}

/// `e` with each recursive call `n(s \ {elem})` (or `f[s \ {elem}]` for `n` the function
/// `f`'s `f!app`) replaced by [`FOLD_ACC`], counting them; clears `ok` where a name the
/// call reads is bound again inside `e`, so the call would read another value
fn replace_calls(e: &Ast, n: &str, s: &str, elem: &str, calls: &mut usize, ok: &mut bool) -> Ast {
    let rest = |arg: &Ast| {
        matches!(arg, Ast::Bin("\\", l, r)
            if matches!(&**l, Ast::Ident(y) if y == s)
                && matches!(&**r, Ast::SetEnum(xs) if matches!(xs.as_slice(), [Ast::Ident(z)] if z == elem)))
    };
    let fname = n.strip_suffix(warpspec_syntax::lower::FUNCTION_APP);
    let is_call = match e {
        Ast::Apply(m, args) => m == n && matches!(args.as_slice(), [a] if rest(a)),
        Ast::App(f, args) => {
            matches!(&**f, Ast::Ident(m) if Some(m.as_str()) == fname)
                && matches!(args.as_slice(), [a] if rest(a))
        }
        _ => false,
    };
    if is_call {
        *calls += 1;
        return Ast::Ident(FOLD_ACC.into());
    }
    if !*ok || rebinds(e, &[n, s, elem]) {
        *ok = false;
        return e.clone();
    }
    warpspec_syntax::lower::map_children(e, &mut |c| replace_calls(c, n, s, elem, calls, ok))
}

/// Whether `e` itself binds one of `names`: a quantifier, CHOOSE, set or function
/// constructor's bound, a LAMBDA's parameter or a LET definition
fn rebinds(e: &Ast, names: &[&str]) -> bool {
    let hit = |x: &str| names.contains(&x);
    let bound = |bs: &[Bound]| bs.iter().any(|b| b.names.iter().any(|x| hit(x)));
    match e {
        Ast::Quant(_, bs, _) | Ast::SetMap(_, bs) | Ast::FuncCons(bs, _) => bound(bs),
        Ast::Choose(b, _) | Ast::SetFilter(b, _) => bound(std::slice::from_ref(&**b)),
        Ast::Lambda(ps, _) => ps.iter().any(|p| hit(p)),
        Ast::Let(defs, _) => defs
            .iter()
            .any(|d| hit(&d.name) || d.params.iter().any(|p| hit(p))),
        _ => false,
    }
}

/// Whether `v` is an integer, Boolean, string or model value, a fold's accumulator that
/// keeps one type whichever members the set holds
fn is_scalar(v: &V) -> bool {
    match v {
        V::C(c) => matches!(c, CV::Int(_) | CV::Bool(_) | CV::Str(_) | CV::Model(_)),
        V::I(_) | V::B(_) => true,
        V::E(u, _) => u
            .list
            .iter()
            .all(|c| matches!(c, CV::Int(_) | CV::Bool(_) | CV::Str(_) | CV::Model(_))),
        _ => false,
    }
}

fn leak(a: Ast) -> &'static Ast {
    // a fold's step is built once per operator body, which lives as long as the generator
    Box::leak(Box::new(a))
}
