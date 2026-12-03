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
//!   constructor writes them, `/\ f = v` per field, or `f = v` for a record of one field
//! - a `_format` field is a Java format string each other field is written through, with the
//!   name as its first argument and the value as its second
//! - an evaluation error prints the state's variables and `_ALIASEvalError` with the message
//! - a value that is no record prints the state's variables
//! - an ALIAS of constant level prints the state's variables and an `_ALIASEvalError`
//!   saying so, as TLC does
//!
//! What the stager cannot fold is no TLC behavior, so it is refused rather than printed

use std::collections::{BTreeMap, HashMap};
use std::rc::Rc;

use serde_json::{Map, Value, json};
use warpspec_syntax::lower::{Ast, Def};
use warpspec_syntax::resolved::Level;

use crate::cv::{CV, EVAL_ERROR, R};
use crate::layout::value;
use crate::stage::{Cx, Gen, V};

/// The field TLC reads a format string from
const FORMAT: &str = "_format";

/// The field TLC reports an error evaluating the ALIAS in
const EVAL_ERROR_FIELD: &str = "_ALIASEvalError";

/// The cfg's ALIAS, checked to name an operator TLC can evaluate on a state
pub struct Alias<'a> {
    name: String,
    def: &'a Def,
    level: Level,
    /// The field order the record constructor at the top of the body writes
    order: Vec<String>,
}

/// What one state aliases to
#[derive(Debug, PartialEq)]
pub enum Aliased {
    /// A record's fields, in the order TLC prints them, and the `_format` it gave
    Fields {
        fields: Vec<(String, CV)>,
        format: Option<String>,
    },
    /// TLC's evaluation error, which prints the state's variables and the message
    EvalError(String),
    /// A value that is no record, which prints the state's variables
    NotRecord(CV),
}

impl<'a> Alias<'a> {
    /// The ALIAS `name`, refused unless it names an operator without parameters whose level
    /// is below temporal; `levels` gives SANY's level of each definition in scope
    pub fn new(g: &Gen<'a>, name: &str, levels: &HashMap<String, Level>) -> R<Self> {
        let def = *g
            .defs
            .get(name)
            .ok_or_else(|| format!("ALIAS {name}: no operator {name} is defined"))?;
        if !def.params.is_empty() {
            return Err(format!(
                "ALIAS {name}: {name} takes parameters, and an ALIAS must not"
            ));
        }
        let level = levels.get(name).copied().unwrap_or(Level::State);
        if level == Level::Temporal {
            return Err(format!(
                "ALIAS {name}: {name} is a temporal formula, which TLC cannot evaluate on a state"
            ));
        }
        Ok(Self {
            name: name.to_string(),
            def,
            level,
            order: written_order(g, &def.body, 0).unwrap_or_default(),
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
        let v = match g.ev(&mut cx, &None, &self.def.body) {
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
        let c = match (fold(v), cx.checks.is_empty()) {
            (Some(c), true) => c,
            _ => {
                return Err(self.refusal(
                    "its value depends on more than the state's variables and their successors",
                ));
            }
        };
        let CV::Rec(fields) = c else {
            return Ok(Aliased::NotRecord(c));
        };
        let mut format = None;
        let mut rest = Vec::new();
        for (n, v) in fields {
            if n != FORMAT {
                rest.push((n, v));
                continue;
            }
            match v {
                CV::Str(f) => format = Some(f),
                v => {
                    return Err(format!(
                        "ALIAS {}: its {FORMAT} field is {v}, where TLC needs a string",
                        self.name
                    ));
                }
            }
        }
        // the constructor's order first, then any other fields in value order
        rest.sort_by_key(|(n, _)| self.order.iter().position(|o| o == n).unwrap_or(usize::MAX));
        Ok(Aliased::Fields {
            fields: rest,
            format,
        })
    }

    fn refusal(&self, why: &str) -> String {
        format!(
            "ALIAS {} cannot be evaluated: {why}; rewrite the ALIAS, or remove it from the cfg to print the state's variables",
            self.name
        )
    }
}

/// The field names of the record constructor `e` is, through definitions without
/// parameters and LETs, in the order written
fn written_order(g: &Gen, e: &Ast, depth: u32) -> Option<Vec<String>> {
    if depth > 64 {
        return None;
    }
    match e {
        Ast::Record(fs) => Some(fs.iter().map(|(n, _)| n.clone()).collect()),
        Ast::Let(_, body) => written_order(g, body, depth + 1),
        Ast::Ident(n) if !g.vars.contains(n) => {
            let d = g.defs.get(n.as_str())?;
            d.params
                .is_empty()
                .then(|| written_order(g, &d.body, depth + 1))?
        }
        _ => None,
    }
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

/// `a` printed as TLC prints it, `state` being the state's variables in declaration order
pub fn print(a: &Aliased, state: &[(String, CV)]) -> R<Printed> {
    let raw = || state.to_vec();
    let (fields, format) = match a {
        Aliased::Fields { fields, format } => (fields.clone(), format.as_deref()),
        Aliased::EvalError(m) => {
            let mut fs = raw();
            fs.push((EVAL_ERROR_FIELD.to_string(), CV::Str(m.clone())));
            (fs, None)
        }
        Aliased::NotRecord(_) => (raw(), None),
    };
    let shown: Vec<(&str, String)> = fields
        .iter()
        .map(|(n, v)| (n.as_str(), value(v).to_tla()))
        .collect();
    let mut text = String::new();
    for (n, v) in &shown {
        match format {
            Some(f) => text.push_str(&java_format(f, n, v)?),
            None if shown.len() == 1 => text.push_str(&format!("{n} = {v}\n")),
            None => text.push_str(&format!("/\\ {n} = {v}\n")),
        }
    }
    let object = |f: &dyn Fn(&CV) -> Value| {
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
        tla: object(&|v| json!(value(v).to_tla())),
        vars: object(&|v| value(v).to_json()),
    })
}

/// Java's `String.format(f, name, value)` for the conversions a TLC `_format` can use: `%s`
/// and `%S`, with an argument index (`%2$s`), a `-` flag and a width, `%n` and `%%`
fn java_format(f: &str, name: &str, value: &str) -> R<String> {
    let args = [name, value];
    let bad = |spec: &str| {
        format!(
            "the ALIAS's {FORMAT} {f:?} uses {spec}, where only %s, %S, %n and %% with an argument index, a - flag and a width are supported"
        )
    };
    let mut out = String::new();
    let mut next = 0;
    let mut cs = f.char_indices().peekable();
    while let Some((i, c)) = cs.next() {
        if c != '%' {
            out.push(c);
            continue;
        }
        let mut spec = String::new();
        let conv = loop {
            match cs.next() {
                Some((_, c)) if c.is_ascii_digit() || c == '$' || c == '-' => spec.push(c),
                Some((_, c)) => break c,
                None => return Err(bad(&f[i..])),
            }
        };
        let (index, rest) = match spec.split_once('$') {
            Some((n, rest)) => (Some(n.parse::<usize>().map_err(|_| bad(&f[i..]))?), rest),
            None => (None, spec.as_str()),
        };
        let (left, width) = match rest.strip_prefix('-') {
            Some(w) => (true, w),
            None => (false, rest),
        };
        let width: usize = if width.is_empty() {
            0
        } else {
            width.parse().map_err(|_| bad(&f[i..]))?
        };
        match conv {
            '%' | 'n' if spec.is_empty() => out.push(if conv == 'n' { '\n' } else { '%' }),
            's' | 'S' => {
                let k = match index {
                    Some(0) => return Err(bad(&f[i..])),
                    Some(k) => k - 1,
                    None => {
                        next += 1;
                        next - 1
                    }
                };
                let arg = args.get(k).ok_or_else(|| {
                    format!("the ALIAS's {FORMAT} {f:?} formats more than a name and a value")
                })?;
                let arg = if conv == 'S' {
                    arg.to_uppercase()
                } else {
                    arg.to_string()
                };
                let pad = " ".repeat(width.saturating_sub(arg.chars().count()));
                if left {
                    out.push_str(&arg);
                    out.push_str(&pad);
                } else {
                    out.push_str(&pad);
                    out.push_str(&arg);
                }
            }
            _ => return Err(bad(&format!("%{spec}{conv}"))),
        }
    }
    Ok(out)
}

/// A value as a trace prints it (`warpspec_trace::Val::to_tla`), read back as a constant
pub fn parse_value(text: &str) -> R<CV> {
    let mut p = Parser {
        s: text.as_bytes(),
        at: 0,
        text,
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
                    // a set the trace printed by its description, not a model value
                    "Nat" | "Int" | "Real" | "STRING" | "BOOLEAN" | "SUBSET" | "UNION" | "Seq" => {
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
        ];
        for text in cases {
            let cv = parse_value(text).unwrap_or_else(|e| panic!("{text}: {e}"));
            assert_eq!(value(&cv).to_tla(), text, "{cv:?}");
        }
        // TLC's equalities hold on the values read: a function on 1..n is a tuple, and one
        // on names a record
        assert_eq!(
            parse_value("(1 :> a @@ 2 :> b)").unwrap(),
            parse_value("<<a, b>>").unwrap()
        );
        assert_eq!(
            parse_value(r#"("a" :> 1)"#).unwrap(),
            parse_value("[a |-> 1]").unwrap()
        );
        for bad in ["Nat", "SUBSET {a}", "{1,", "\"open", "[a |-> ]", "1 2"] {
            assert!(parse_value(bad).is_err(), "{bad}");
        }
    }

    #[test]
    fn records_print_as_tlc_prints_an_aliased_state() {
        let two = Aliased::Fields {
            fields: vec![("sum".into(), CV::Int(2)), ("nx".into(), CV::Int(0))],
            format: None,
        };
        let p = print(&two, &[]).unwrap();
        assert_eq!(p.text, "/\\ sum = 2\n/\\ nx = 0\n");
        assert_eq!(p.tla.to_string(), r#"{"nx":"0","sum":"2"}"#);
        assert_eq!(p.vars.to_string(), r#"{"nx":0,"sum":2}"#);

        let one = Aliased::Fields {
            fields: vec![("a".into(), CV::Str("q\"z".into()))],
            format: None,
        };
        assert_eq!(print(&one, &[]).unwrap().text, "a = \"q\\\"z\"\n");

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

        let fmt = Aliased::Fields {
            fields: vec![("a".into(), CV::Int(0)), ("b".into(), CV::Int(2))],
            format: Some("%2$s<-%1$s%n".into()),
        };
        assert_eq!(print(&fmt, &[]).unwrap().text, "0<-a\n2<-b\n");
    }

    #[test]
    fn formats_as_java_does_or_refuses() {
        assert_eq!(java_format("%s := %s\n", "a", "1").unwrap(), "a := 1\n");
        assert_eq!(java_format("%-4s|%3s%%", "a", "1").unwrap(), "a   |  1%");
        assert_eq!(java_format("%S=%1$s", "ab", "1").unwrap(), "AB=ab");
        assert!(java_format("%d", "a", "1").is_err());
        assert!(java_format("%s %s %s", "a", "1").is_err());
        assert!(java_format("50%", "a", "1").is_err());
    }
}
