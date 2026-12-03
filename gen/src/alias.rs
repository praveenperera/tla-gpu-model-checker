//! `ALIAS`: each counterexample state printed through the cfg's ALIAS operator, as TLC prints
//! it (`Tool.evalAlias`, `RecordValue.PrintTLCState`)
//!
//! The ALIAS changes no generated code. After a run, `--eval-alias` reads the states of every
//! trace as the TLA+ text the trace printed, binds the variables to those values and the
//! primed variables to the next state's, and folds the ALIAS with the same staged evaluation
//! the model was generated with, so every backend's trace is aliased the same way. TLC's
//! rules follow:
//!
//! - a record prints its fields in place of the variables, in the order the record
//!   constructor that built it writes them, `/\ f = v` per field, or `f = v` for a record of
//!   one field; records nested in it keep their constructors' order too
//! - a function on strings prints as a record, and a function constructor over an empty
//!   domain as a record without fields
//! - a `_format` field is a Java format string each other field is written through, with the
//!   name as its first argument and the value as its second
//! - an evaluation error prints the state's variables and `_ALIASEvalError` with the message
//! - a value that is no record, `<<>>` included, prints the state's variables
//! - an ALIAS of constant level prints the state's variables and an `_ALIASEvalError`
//!   saying so, as TLC does
//!
//! What the stager cannot fold is no TLC behavior: a state it cannot fold the ALIAS on prints
//! its variables, and the check reports why

use std::collections::{BTreeMap, HashMap, HashSet};
use std::rc::Rc;

use serde_json::{Map, Value, json};
use warpspec_syntax::lower::{Ast, Def};
use warpspec_syntax::resolved::Level;
use warpspec_trace::Val;

use crate::cv::{CV, EVAL_ERROR, R, Sym};
use crate::layout::value;
use crate::stage::{Bind, Cx, Env, Gen, V, lookup};

/// The field TLC reads a format string from
const FORMAT: &str = "_format";

/// The field TLC reports an error evaluating the ALIAS in
const EVAL_ERROR_FIELD: &str = "_ALIASEvalError";

/// How deep `Alias::shaped` follows constructors, definitions and calls before it takes the
/// rest as a value, whose records then print with sorted fields
const MAX_SHAPE_DEPTH: u32 = 64;

/// The cfg's ALIAS, checked to name an operator TLC can evaluate on a state
pub struct Alias<'a> {
    name: String,
    def: &'a Def,
    level: Level,
}

/// What one state aliases to
#[derive(Debug, PartialEq)]
pub enum Aliased {
    /// A record's fields, in the order TLC prints them, and the `_format` it gave
    Fields {
        fields: Vec<(String, Val)>,
        format: Option<String>,
    },
    /// TLC's evaluation error, which prints the state's variables and the message
    EvalError(String),
    /// A value that is no record, which prints the state's variables
    NotRecord(CV),
    /// A state the stager cannot fold the ALIAS on, which TLC would evaluate; it prints the
    /// state's variables, and the check reports why
    Refused(String),
}

/// A value with the field order of the record constructors that built it, which TLC prints,
/// where a [`CV`]'s record fields are sorted
#[derive(Debug, Clone, PartialEq)]
enum Shaped {
    /// A record constructor's fields, in the order written
    Rec(Vec<(String, Shaped)>),
    /// A tuple constructor's items
    Tup(Vec<Shaped>),
    /// A function constructor's value, which TLC holds as a function even over an empty
    /// domain, where `<<>>` is a tuple
    Fun(CV),
    /// Any other value, whose records TLC holds with sorted fields
    Val(CV),
}

impl Shaped {
    fn cv(&self) -> CV {
        match self {
            Shaped::Rec(fs) => CV::rec(fs.iter().map(|(n, v)| (n.clone(), v.cv())).collect()),
            Shaped::Tup(xs) => CV::Tup(xs.iter().map(Shaped::cv).collect()),
            Shaped::Fun(c) | Shaped::Val(c) => c.clone(),
        }
    }

    fn val(&self) -> Val {
        match self {
            Shaped::Rec(fs) => Val::Rec(fs.iter().map(|(n, v)| (n.clone(), v.val())).collect()),
            Shaped::Tup(xs) => Val::Seq(xs.iter().map(Shaped::val).collect()),
            Shaped::Fun(c) | Shaped::Val(c) => value(c),
        }
    }

    /// The fields TLC prints the value as, None when it is no record
    fn fields(self) -> Option<Vec<(String, Shaped)>> {
        let sorted = |c: CV| match c {
            CV::Rec(fs) => Some(fs.into_iter().map(|(n, v)| (n, Shaped::Val(v))).collect()),
            _ => None,
        };
        match self {
            Shaped::Rec(fs) => Some(fs),
            Shaped::Fun(CV::Tup(xs)) if xs.is_empty() => Some(Vec::new()),
            Shaped::Fun(c) | Shaped::Val(c) => sorted(c),
            Shaped::Tup(_) => None,
        }
    }
}

impl<'a> Alias<'a> {
    /// The ALIAS `name`, through the cfg's substitutions (`Original <- Replacement`), refused
    /// unless it names an operator without parameters whose level is below temporal;
    /// `levels` gives SANY's level of each definition in scope
    pub fn new(g: &Gen<'a>, name: &str, levels: &HashMap<String, Level>) -> R<Self> {
        let mut op = name;
        let mut seen = vec![name];
        while let Some(r) = g.subst.get(op).filter(|r| *r != op) {
            if seen.contains(&r.as_str()) {
                return Err(format!(
                    "ALIAS {name}: the cfg's substitutions {} loop",
                    seen.join(" <- ")
                ));
            }
            seen.push(r);
            op = r;
        }
        let named = if op == name {
            name.to_string()
        } else {
            format!("{name} (substituted by {op})")
        };
        let def = *g
            .defs
            .get(op)
            .ok_or_else(|| format!("ALIAS {named}: no operator {op} is defined"))?;
        if !def.params.is_empty() {
            return Err(format!(
                "ALIAS {named}: {op} takes parameters, and an ALIAS must not"
            ));
        }
        let level = levels.get(op).copied().unwrap_or(Level::State);
        if level == Level::Temporal {
            return Err(format!(
                "ALIAS {named}: {op} is a temporal formula, which TLC cannot evaluate on a state"
            ));
        }
        Ok(Self {
            name: name.to_string(),
            def,
            level,
        })
    }

    pub fn name(&self) -> &str {
        &self.name
    }

    /// The ALIAS on the step from `cur` to `next` (the state itself for a trace's last
    /// state); an error is something the stager cannot fold, which TLC would evaluate
    pub fn eval(
        &self,
        g: &Gen<'a>,
        cur: &BTreeMap<String, CV>,
        next: &BTreeMap<String, CV>,
    ) -> R<Aliased> {
        if self.level == Level::Constant {
            return Ok(Aliased::EvalError(format!(
                "The alias {} cannot be a constant.",
                self.name
            )));
        }
        let consts = |s: &BTreeMap<String, CV>| -> BTreeMap<String, V> {
            s.iter()
                .map(|(k, v)| (k.clone(), V::C(v.clone())))
                .collect()
        };
        // the unprimed variables read `over`, as B's do in `A \cdot B`, and the primed ones
        // read the successor's values as assigned
        let mut cx = Cx {
            over: Some(Rc::new(consts(cur))),
            assigns: consts(next),
            ..Default::default()
        };
        let v = match self.shaped(g, &mut cx, &None, &self.def.body, 0) {
            Ok(v) => v,
            Err(m) => {
                return match m.strip_prefix(EVAL_ERROR) {
                    Some(m) => Ok(Aliased::EvalError(m.to_string())),
                    None => Err(self.refusal(&m)),
                };
            }
        };
        if let Some(m) = cx.failed.take() {
            return Ok(Aliased::EvalError(m));
        }
        if !cx.checks.is_empty() {
            return Err(self.refusal(
                "its value depends on more than the state's variables and their successors",
            ));
        }
        let Some(fields) = v.clone().fields() else {
            return Ok(Aliased::NotRecord(v.cv()));
        };
        let mut format = None;
        let mut rest = Vec::new();
        for (n, v) in fields {
            if n != FORMAT {
                rest.push((n, v.val()));
                continue;
            }
            match v.cv() {
                CV::Str(f) => format = Some(f),
                v => {
                    return Err(format!(
                        "ALIAS {}: its {FORMAT} field is {v}, where TLC needs a string",
                        self.name
                    ));
                }
            }
        }
        Ok(Aliased::Fields {
            fields: rest,
            format,
        })
    }

    /// The ALIAS on one step as `--eval-alias` reports it: what it aliased to (`kind`), the
    /// state's text and its JSON `tla` and `vars`, and for a state printed through its
    /// variables why
    pub fn step(
        &self,
        g: &Gen<'a>,
        cur: &BTreeMap<String, CV>,
        next: &BTreeMap<String, CV>,
        state: &[(String, CV)],
    ) -> Value {
        let aliased = self.eval(g, cur, next).unwrap_or_else(Aliased::Refused);
        let (aliased, p) = match print(&aliased, state) {
            Ok(p) => (aliased, p),
            Err(m) => {
                let refused = Aliased::Refused(format!("ALIAS {}: {m}", self.name));
                let p = print(&refused, state).expect("a state's variables print");
                (refused, p)
            }
        };
        let mut out = json!({"text": p.text, "tla": p.tla, "vars": p.vars});
        match aliased {
            Aliased::Fields { .. } => out["kind"] = "fields".into(),
            Aliased::EvalError(m) => {
                out["kind"] = "eval_error".into();
                out["message"] = m.into();
            }
            Aliased::NotRecord(v) => {
                out["kind"] = "not_record".into();
                out["value"] = value(&v).to_tla().into();
            }
            Aliased::Refused(m) => {
                out["kind"] = "refused".into();
                out["message"] = m.into();
            }
        }
        out
    }

    /// `e`'s value, following the record and tuple constructors, IF and CASE arms, LETs,
    /// definitions and calls TLC builds it through, so each record keeps the field order its
    /// constructor writes; anything else is staged as a value
    fn shaped(&self, g: &Gen<'a>, cx: &mut Cx, env: &Env<'a>, e: &'a Ast, depth: u32) -> R<Shaped> {
        let leaf = |cx: &mut Cx| -> R<V> { g.ev(cx, env, e) };
        let folded = |v: V| {
            fold(v).ok_or_else(|| {
                "its value depends on more than the state's variables and their successors"
                    .to_string()
            })
        };
        if depth > MAX_SHAPE_DEPTH {
            return leaf(cx).and_then(folded).map(Shaped::Val);
        }
        let d = depth + 1;
        match e {
            Ast::Record(fs) => {
                let mut out = Vec::new();
                for (n, x) in fs {
                    out.push((n.clone(), self.shaped(g, cx, env, x, d)?));
                }
                Ok(Shaped::Rec(out))
            }
            Ast::Tuple(xs) => {
                let mut out = Vec::new();
                for x in xs {
                    out.push(self.shaped(g, cx, env, x, d)?);
                }
                Ok(Shaped::Tup(out))
            }
            Ast::FuncCons(..) => leaf(cx).and_then(folded).map(Shaped::Fun),
            Ast::If(c, a, b) => match g.ev(cx, env, c)? {
                V::C(CV::Bool(true)) => self.shaped(g, cx, env, a, d),
                V::C(CV::Bool(false)) => self.shaped(g, cx, env, b, d),
                _ => leaf(cx).and_then(folded).map(Shaped::Val),
            },
            // TLC takes the first arm whose condition holds
            Ast::Case(arms, other) => {
                for (c, x) in arms {
                    match g.ev(cx, env, c)? {
                        V::C(CV::Bool(true)) => return self.shaped(g, cx, env, x, d),
                        V::C(CV::Bool(false)) => {}
                        _ => return leaf(cx).and_then(folded).map(Shaped::Val),
                    }
                }
                match other {
                    Some(o) => self.shaped(g, cx, env, o, d),
                    None => leaf(cx).and_then(folded).map(Shaped::Val),
                }
            }
            Ast::Let(defs, body) => {
                let env2 = g.bind_let(env, defs);
                self.shaped(g, cx, &env2, body, d)
            }
            Ast::Ident(n) => match lookup(env, n) {
                Some(Bind::Lazy(a, e2)) => {
                    let (a, e2) = (*a, e2.clone());
                    self.shaped(g, cx, &e2, a, d)
                }
                Some(_) => leaf(cx).and_then(folded).map(Shaped::Val),
                None => match global_body(g, n) {
                    Some(body) => self.shaped(g, cx, &None, body, d),
                    None => leaf(cx).and_then(folded).map(Shaped::Val),
                },
            },
            // a recursive operator is staged as a value, as the stager calls it by value
            Ast::Apply(n, args) if !g.is_recursive_name(env, n) => {
                match g.user_call(env, n, args)? {
                    Some((body, e2)) => self.shaped(g, cx, &e2, body, d),
                    None => leaf(cx).and_then(folded).map(Shaped::Val),
                }
            }
            _ => leaf(cx).and_then(folded).map(Shaped::Val),
        }
    }

    fn refusal(&self, why: &str) -> String {
        format!(
            "ALIAS {} cannot be evaluated: {why}; rewrite the ALIAS, or remove it from the cfg to print the state's variables",
            self.name
        )
    }
}

/// The body of the module-level definition without parameters `n` names, through the cfg's
/// substitutions, as the stager reads a name no LET or parameter binds; None for a variable,
/// a constant the cfg gives a value, or anything else
fn global_body<'a>(g: &Gen<'a>, n: &str) -> Option<&'a Ast> {
    let mut n = n;
    for _ in 0..=g.subst.len() {
        if g.vars.iter().any(|v| v == n) || g.consts.contains_key(n) {
            return None;
        }
        match g.subst.get(n) {
            Some(r) if r != n => n = r,
            _ => {
                let d = g.defs.get(n).filter(|d| d.params.is_empty())?;
                return Some(&d.body);
            }
        }
    }
    None
}

/// `v` as a constant, when every part of it is one
fn fold(v: V) -> Option<CV> {
    Some(match v {
        V::C(c) => c,
        V::Rec(fs) => CV::rec(
            fs.into_iter()
                .map(|(k, v)| Some((k, fold(v)?)))
                .collect::<Option<_>>()?,
        ),
        V::Fun(kv) => CV::fun(
            kv.into_iter()
                .map(|(k, v)| Some((k, fold(v)?)))
                .collect::<Option<_>>()?,
        ),
        V::Tup(xs) => CV::Tup(xs.into_iter().map(fold).collect::<Option<_>>()?),
        V::Elems(xs) => CV::set(xs.into_iter().map(fold).collect::<Option<_>>()?),
        _ => return None,
    })
}

/// One state as TLC prints it through the ALIAS, and as the trace's JSON `tla` and `vars`
pub struct Printed {
    pub text: String,
    pub tla: Value,
    pub vars: Value,
}

/// `a` printed as TLC prints it, `state` being the state's variables in declaration order.
/// The text is what TLC prints before the newline that ends a state: a line per field, or
/// whatever a `_format` writes
pub fn print(a: &Aliased, state: &[(String, CV)]) -> R<Printed> {
    let raw =
        || -> Vec<(String, Val)> { state.iter().map(|(n, v)| (n.clone(), value(v))).collect() };
    let (fields, format) = match a {
        Aliased::Fields { fields, format } => (fields.clone(), format.as_deref()),
        Aliased::EvalError(m) => {
            let mut fs = raw();
            fs.push((EVAL_ERROR_FIELD.to_string(), Val::Str(m.clone())));
            (fs, None)
        }
        Aliased::NotRecord(_) | Aliased::Refused(_) => (raw(), None),
    };
    let shown: Vec<(&str, String)> = fields
        .iter()
        .map(|(n, v)| (n.as_str(), v.to_tla()))
        .collect();
    let mut text = String::new();
    for (n, v) in &shown {
        match format {
            Some(f) => text.push_str(&java_format(f, n, v)?),
            None if shown.len() == 1 => text.push_str(&format!("{n} = {v}\n")),
            None => text.push_str(&format!("/\\ {n} = {v}\n")),
        }
    }
    let object = |f: &dyn Fn(&Val) -> Value| {
        Value::Object(
            fields
                .iter()
                .map(|(n, v)| (n.clone(), f(v)))
                .collect::<BTreeMap<_, _>>()
                .into_iter()
                .collect::<Map<_, _>>(),
        )
    };
    Ok(Printed {
        text,
        tla: object(&|v| json!(v.to_tla())),
        vars: object(&Val::to_json),
    })
}

/// Java's `String.format(f, name, value)` for the conversions a TLC `_format` can use:
/// `%[index$][-][width][.precision]s` (and `S`), `%n` and `%%`. Anything else Java rejects or
/// formats as no string is refused, as Java's exception stops TLC's trace
fn java_format(f: &str, name: &str, value: &str) -> R<String> {
    let args = [name, value];
    let bad = |spec: &str| {
        format!(
            "the ALIAS's {FORMAT} {f:?} uses {spec}, where only %s and %S (with an argument index, a - flag with a width, a width and a precision), %n and %% are supported"
        )
    };
    let digits = |cs: &mut std::iter::Peekable<std::str::CharIndices>| {
        let mut d = String::new();
        while let Some((_, c)) = cs.next_if(|(_, c)| c.is_ascii_digit()) {
            d.push(c);
        }
        d
    };
    let mut out = String::new();
    let mut next = 0;
    let mut cs = f.char_indices().peekable();
    while let Some((i, c)) = cs.next() {
        if c != '%' {
            out.push(c);
            continue;
        }
        // Java's `%(\d+\$)?([-#+ 0,(<]*)(\d+)?(\.\d+)?([a-zA-Z%])`: a run of digits is an
        // argument index when a `$` follows it, and a leading 0 is a flag, not a width
        let spec_end = |cs: &mut std::iter::Peekable<std::str::CharIndices>| {
            cs.peek().map_or(f.len(), |(j, _)| *j)
        };
        let mut index = None;
        if cs.peek().is_some_and(|(_, c)| matches!(c, '1'..='9')) {
            let save = cs.clone();
            let d = digits(&mut cs);
            if cs.next_if(|(_, c)| *c == '$').is_some() {
                index = Some(
                    d.parse::<usize>()
                        .map_err(|_| bad(&f[i..spec_end(&mut cs)]))?,
                );
            } else {
                cs = save;
            }
        }
        let mut flags = String::new();
        while let Some((_, c)) = cs.next_if(|(_, c)| "-#+ 0,(<".contains(*c)) {
            flags.push(c);
        }
        let width = digits(&mut cs);
        let precision = cs.next_if(|(_, c)| *c == '.').map(|_| digits(&mut cs));
        let Some((_, conv)) = cs.next() else {
            return Err(bad(&f[i..]));
        };
        let spec = &f[i..spec_end(&mut cs)];
        let bare = index.is_none() && flags.is_empty() && width.is_empty() && precision.is_none();
        match conv {
            'n' if bare => out.push('\n'),
            '%' if bare => out.push('%'),
            's' | 'S' => {
                // a - flag needs a width, and no other flag applies to a string
                if !(flags.is_empty() || flags == "-" && !width.is_empty()) {
                    return Err(bad(spec));
                }
                let precision = match precision {
                    Some(p) => Some(p.parse::<usize>().map_err(|_| bad(spec))?),
                    None => None,
                };
                let k = match index {
                    Some(k) => k - 1,
                    None => {
                        next += 1;
                        next - 1
                    }
                };
                let arg = args.get(k).ok_or_else(|| {
                    format!("the ALIAS's {FORMAT} {f:?} formats more than a name and a value")
                })?;
                let mut arg: String = match precision {
                    Some(p) => arg.chars().take(p).collect(),
                    None => arg.to_string(),
                };
                if conv == 'S' {
                    arg = arg.to_uppercase();
                }
                let width: usize = if width.is_empty() {
                    0
                } else {
                    width.parse().map_err(|_| bad(spec))?
                };
                let pad = " ".repeat(width.saturating_sub(arg.chars().count()));
                if flags == "-" {
                    out.push_str(&arg);
                    out.push_str(&pad);
                } else {
                    out.push_str(&pad);
                    out.push_str(&arg);
                }
            }
            _ => return Err(bad(spec)),
        }
    }
    Ok(out)
}

/// The model values the cfg gives the constants, which a trace prints by name; a model value
/// may be named as a set is, such as `Nat`
pub fn model_values(g: &Gen) -> HashSet<String> {
    fn walk(c: &CV, out: &mut HashSet<String>) {
        match c {
            CV::Model(m) => {
                out.insert(m.clone());
            }
            CV::Tup(xs) | CV::Set(xs) => xs.iter().for_each(|x| walk(x, out)),
            CV::Rec(fs) => fs.iter().for_each(|(_, x)| walk(x, out)),
            CV::Fun(kv) => kv.iter().for_each(|(k, x)| {
                walk(k, out);
                walk(x, out);
            }),
            _ => {}
        }
    }
    let mut out = HashSet::new();
    g.consts.values().for_each(|c| walk(c, &mut out));
    out
}

/// A value as a trace prints it (`warpspec_trace::Val::to_tla`), read back as a constant;
/// `models` are the model values a name reads as before any set it could name
pub fn parse_value(text: &str, models: &HashSet<String>) -> R<CV> {
    let mut p = Parser {
        s: text.as_bytes(),
        at: 0,
        text,
        models,
    };
    let v = p.value()?;
    p.ws();
    if p.at != p.s.len() {
        return Err(p.err("the end of the value"));
    }
    Ok(v)
}

struct Parser<'t> {
    s: &'t [u8],
    at: usize,
    text: &'t str,
    models: &'t HashSet<String>,
}

impl Parser<'_> {
    fn err(&self, want: &str) -> String {
        format!(
            "cannot read the state value {:?}: expected {want} at byte {}",
            self.text, self.at
        )
    }

    fn ws(&mut self) {
        while self.s.get(self.at).is_some_and(u8::is_ascii_whitespace) {
            self.at += 1;
        }
    }

    fn eat(&mut self, t: &str) -> bool {
        self.ws();
        if self.s[self.at..].starts_with(t.as_bytes()) {
            self.at += t.len();
            true
        } else {
            false
        }
    }

    fn expect(&mut self, t: &str) -> R<()> {
        if self.eat(t) {
            Ok(())
        } else {
            Err(self.err(&format!("{t:?}")))
        }
    }

    /// Values separated by `sep` up to `close`, which may come first
    fn list(&mut self, sep: &str, close: &str, mut item: impl FnMut(&mut Self) -> R<()>) -> R<()> {
        if self.eat(close) {
            return Ok(());
        }
        loop {
            item(self)?;
            if self.eat(close) {
                return Ok(());
            }
            self.expect(sep)?;
        }
    }

    fn name(&mut self) -> R<String> {
        self.ws();
        let start = self.at;
        while self
            .s
            .get(self.at)
            .is_some_and(|c| c.is_ascii_alphanumeric() || *c == b'_')
        {
            self.at += 1;
        }
        if start == self.at {
            return Err(self.err("a name"));
        }
        Ok(self.text[start..self.at].to_string())
    }

    fn value(&mut self) -> R<CV> {
        self.ws();
        let Some(&c) = self.s.get(self.at) else {
            return Err(self.err("a value"));
        };
        match c {
            b'{' => {
                self.at += 1;
                let mut xs = Vec::new();
                self.list(",", "}", |p| {
                    xs.push(p.value()?);
                    Ok(())
                })?;
                Ok(CV::set(xs))
            }
            b'<' => {
                self.expect("<<")?;
                let mut xs = Vec::new();
                self.list(",", ">>", |p| {
                    xs.push(p.value()?);
                    Ok(())
                })?;
                Ok(CV::Tup(xs))
            }
            b'[' => {
                self.at += 1;
                let mut fs = Vec::new();
                self.list(",", "]", |p| {
                    let n = p.name()?;
                    p.expect("|->")?;
                    fs.push((n, p.value()?));
                    Ok(())
                })?;
                Ok(CV::rec(fs))
            }
            b'(' => {
                self.at += 1;
                let mut kv = Vec::new();
                self.list("@@", ")", |p| {
                    let k = p.value()?;
                    p.expect(":>")?;
                    kv.push((k, p.value()?));
                    Ok(())
                })?;
                Ok(CV::fun(kv))
            }
            b'"' => self.string(),
            b'-' | b'0'..=b'9' => {
                let start = self.at;
                self.at += 1;
                while self.s.get(self.at).is_some_and(u8::is_ascii_digit) {
                    self.at += 1;
                }
                self.text[start..self.at]
                    .parse()
                    .map(CV::Int)
                    .map_err(|_| self.err("an integer"))
            }
            _ => {
                let n = self.name()?;
                Ok(match n.as_str() {
                    "TRUE" => CV::Bool(true),
                    "FALSE" => CV::Bool(false),
                    _ if self.models.contains(&n) => CV::Model(n),
                    // a set the trace printed by its description
                    "Nat" => CV::Sym(Box::new(Sym::Nat)),
                    "Int" => CV::Sym(Box::new(Sym::Int)),
                    "STRING" => CV::Sym(Box::new(Sym::Str)),
                    "Real" | "BOOLEAN" | "SUBSET" | "UNION" | "Seq" => {
                        return Err(format!(
                            "cannot read the state value {:?}: it holds a set printed as its description",
                            self.text
                        ));
                    }
                    _ => CV::Model(n),
                })
            }
        }
    }

    fn string(&mut self) -> R<CV> {
        self.at += 1;
        let mut out = String::new();
        let mut chars = self.text[self.at..].char_indices();
        while let Some((i, c)) = chars.next() {
            match c {
                '"' => {
                    self.at += i + 1;
                    return Ok(CV::Str(out));
                }
                '\\' => out.push(match chars.next().map(|(_, c)| c) {
                    Some('"') => '"',
                    Some('\\') => '\\',
                    Some('n') => '\n',
                    Some('t') => '\t',
                    Some('r') => '\r',
                    Some('f') => '\x0c',
                    _ => return Err(self.err("an escape such as \\n")),
                }),
                c => out.push(c),
            }
        }
        Err(self.err("the closing quote"))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn values_read_back_as_traces_print_them() {
        let none = HashSet::new();
        let cases = [
            "0",
            "-3",
            "TRUE",
            "p1",
            r#""say \"hi\"\n\\""#,
            "{}",
            "{1, 2}",
            "<<>>",
            "<<1, <<a, b>>>>",
            "[n |-> 0, who |-> p1]",
            r#"("node-1" :> 0 @@ "ok" :> -3)"#,
            "(p :> 1 @@ q :> {FALSE, TRUE})",
            "{[a |-> {}], [a |-> {1}]}",
            "Nat",
        ];
        for text in cases {
            let cv = parse_value(text, &none).unwrap_or_else(|e| panic!("{text}: {e}"));
            assert_eq!(value(&cv).to_tla(), text, "{cv:?}");
        }
        // TLC's equalities hold on the values read: a function on 1..n is a tuple, and one
        // on names a record
        assert_eq!(
            parse_value("(1 :> a @@ 2 :> b)", &none).unwrap(),
            parse_value("<<a, b>>", &none).unwrap()
        );
        assert_eq!(
            parse_value(r#"("a" :> 1)"#, &none).unwrap(),
            parse_value("[a |-> 1]", &none).unwrap()
        );
        // a name is the set it names unless the cfg declares a model value of that name
        assert_eq!(
            parse_value("Nat", &none).unwrap(),
            CV::Sym(Box::new(Sym::Nat))
        );
        let models = HashSet::from(["Nat".to_string(), "BOOLEAN".to_string()]);
        assert_eq!(
            parse_value("<<Nat, BOOLEAN>>", &models).unwrap(),
            CV::Tup(vec![CV::Model("Nat".into()), CV::Model("BOOLEAN".into())])
        );
        for bad in ["Real", "SUBSET {a}", "{1,", "\"open", "[a |-> ]", "1 2"] {
            assert!(parse_value(bad, &none).is_err(), "{bad}");
        }
    }

    #[test]
    fn records_print_as_tlc_prints_an_aliased_state() {
        let two = Aliased::Fields {
            fields: vec![("sum".into(), Val::Int(2)), ("nx".into(), Val::Int(0))],
            format: None,
        };
        let p = print(&two, &[]).unwrap();
        assert_eq!(p.text, "/\\ sum = 2\n/\\ nx = 0\n");
        assert_eq!(p.tla.to_string(), r#"{"nx":"0","sum":"2"}"#);
        assert_eq!(p.vars.to_string(), r#"{"nx":0,"sum":2}"#);

        let one = Aliased::Fields {
            fields: vec![("a".into(), Val::Str("q\"z".into()))],
            format: None,
        };
        assert_eq!(print(&one, &[]).unwrap().text, "a = \"q\\\"z\"\n");
        let empty = Aliased::Fields {
            fields: Vec::new(),
            format: None,
        };
        assert_eq!(print(&empty, &[]).unwrap().text, "");

        let state = [("x".to_string(), CV::Int(1))];
        let err = Aliased::EvalError("The second argument of \\div is 0.".into());
        let p = print(&err, &state).unwrap();
        assert_eq!(
            p.text,
            "/\\ x = 1\n/\\ _ALIASEvalError = \"The second argument of \\\\div is 0.\"\n"
        );
        assert_eq!(
            p.vars["_ALIASEvalError"],
            "The second argument of \\div is 0."
        );
        let p = print(&Aliased::NotRecord(CV::Int(7)), &state).unwrap();
        assert_eq!(p.text, "x = 1\n");
        assert_eq!(p.vars.to_string(), r#"{"x":1}"#);
        let p = print(&Aliased::Refused("why".into()), &state).unwrap();
        assert_eq!(p.text, "x = 1\n");

        // a record nested in a field keeps the order it was written in
        let nested = Aliased::Fields {
            fields: vec![(
                "r".into(),
                Val::Rec(vec![("z".into(), Val::Int(0)), ("a".into(), Val::Int(1))]),
            )],
            format: None,
        };
        assert_eq!(
            print(&nested, &[]).unwrap().text,
            "r = [z |-> 0, a |-> 1]\n"
        );

        let fmt = Aliased::Fields {
            fields: vec![("a".into(), Val::Int(0)), ("b".into(), Val::Int(2))],
            format: Some("%2$s<-%1$s%n".into()),
        };
        assert_eq!(print(&fmt, &[]).unwrap().text, "0<-a\n2<-b\n");
        let line = Aliased::Fields {
            fields: vec![("a".into(), Val::Int(0)), ("b".into(), Val::Int(2))],
            format: Some("%s=%s".into()),
        };
        assert_eq!(print(&line, &[]).unwrap().text, "a=0b=2");
    }

    #[test]
    fn formats_as_java_does_or_refuses() {
        assert_eq!(java_format("%s := %s\n", "a", "1").unwrap(), "a := 1\n");
        assert_eq!(java_format("%-4s|%3s%%", "a", "1").unwrap(), "a   |  1%");
        assert_eq!(java_format("%S=%1$s", "ab", "1").unwrap(), "AB=ab");
        assert_eq!(java_format("%.1s%2$10s", "ab", "1").unwrap(), "a         1");
        assert_eq!(java_format("%-3.1S|", "ab", "1").unwrap(), "A  |");
        // Java throws on each, which stops TLC's trace
        for bad in [
            "%d", "%s %s %s", "50%", "%0s", "%05s", "%-s", "%+s", "%#s", "%0$s", "%3$s", "%<s",
            "%5n",
        ] {
            assert!(java_format(bad, "a", "1").is_err(), "{bad}");
        }
    }
}
