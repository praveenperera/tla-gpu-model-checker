//! TLC's `-view`: each counterexample state printed as the cfg's VIEW of it rather than its
//! variables (`TLCStateMut.toString`)
//!
//! TLC prints the VIEW's value through its body (`OpApplNode.toString(IValue)`): a tuple with
//! as many elements as the body has parameters (SANY's `allParams`, the constants and
//! variables it reads, directly or through the definitions it uses) prints one line
//! `/\ p = v` per parameter, the parameters in the order of the variables, the tuple's
//! elements in its own order; any other value prints as itself on one line, without the
//! newline that ends a state's lines, so no blank line follows it
//!
//! TLC orders the parameters in a set that holds one of those that are not variables, the
//! first SANY's hash set of them yields, which follows each node's unique id; the generator
//! keeps the first the body's module declares, which is that one unless the ids wrap around
//! a hash bucket boundary. TLC prints the value as it evaluated it, unnormalized, so a record
//! the body builds lists its fields as the body does

use std::collections::BTreeMap;
use std::rc::Rc;

use serde_json::{Value, json};
use warpspec_syntax::lower::{Ast, Def};

use crate::alias::{Aliased, const_bool, print};
use crate::const_eval::to_tlc_string;
use crate::cv::{CV, EVAL_ERROR};
use crate::stage::{Cx, Gen, V};

/// The cfg's VIEW, as `-view` prints a state through it
pub struct View {
    name: String,
    def: Rc<Def>,
    /// The body's parameters as TLC orders them for the lines it prints: the variables in
    /// their order, after the other parameters, which share one place and keep the first
    lines: Vec<String>,
    /// How many parameters the body has, which a tuple's length is compared with
    params: usize,
}

impl View {
    pub fn name(&self) -> &str {
        &self.name
    }

    /// The VIEW `name`, whose definition as its module wrote it is `def`, with SANY's
    /// parameters of its body `all_params`; `vars` are the spec's variables in order
    pub fn new(name: &str, def: Rc<Def>, all_params: &[String], vars: &[String]) -> Self {
        // TLC sorts them in a set ordered by each name's variable index, which is -1 for any
        // other name, so the set keeps one of those: SANY's parameters are in the order the
        // modules declare them, which the stable sort keeps
        let mut ranked: Vec<(Option<usize>, &String)> = all_params
            .iter()
            .map(|p| (vars.iter().position(|v| v == p), p))
            .collect();
        ranked.sort_by_key(|(at, _)| *at);
        ranked.dedup_by_key(|(at, _)| *at);
        Self {
            name: name.to_string(),
            def,
            lines: ranked.into_iter().map(|(_, p)| p.clone()).collect(),
            params: all_params.len(),
        }
    }

    /// The VIEW of `state` as `--eval-alias` reports it under `-view`: the state's text, and
    /// for a state it cannot print why (`kind` "refused"), which then prints its variables
    pub fn step(&self, g: &Gen, state: &[(String, CV)]) -> Value {
        match self.text(g, state) {
            Ok(text) => json!({"kind": "view", "text": text}),
            Err(m) => {
                let refused = Aliased::Refused(m.clone());
                let p = print(&refused, state).expect("a state's variables print");
                json!({"kind": "refused", "message": m, "text": p.text})
            }
        }
    }

    fn text(&self, g: &Gen, state: &[(String, CV)]) -> Result<String, String> {
        let v = self.eval(g, state)?;
        let body = &self.def.body;
        match &v {
            CV::Tup(xs) if xs.len() == self.params => Ok(self
                .lines
                .iter()
                .zip(xs)
                .enumerate()
                .map(|(i, (p, x))| {
                    let x = match element(g, body, i) {
                        Some(e) => printed(g, e, x, 0),
                        None => to_tlc_string(x),
                    };
                    format!("/\\ {p} = {x}\n")
                })
                .collect()),
            _ => Ok(printed(g, body, &v, 0)),
        }
    }

    fn eval(&self, g: &Gen, state: &[(String, CV)]) -> Result<CV, String> {
        let name = &self.name;
        let cannot = |why: &str| format!("-view: VIEW {name} cannot be printed: {why}");
        let over: BTreeMap<String, V> = state
            .iter()
            .map(|(k, v)| (k.clone(), V::C(v.clone())))
            .collect();
        let mut cx = Cx {
            over: Some(Rc::new(over)),
            ..Default::default()
        };
        let v =
            g.ev(&mut cx, &None, &self.def.body)
                .map_err(|m| match m.strip_prefix(EVAL_ERROR) {
                    Some(m) => cannot(&format!(
                        "evaluating it fails ({m}), where TLC's printing stops"
                    ))
                    .to_string(),
                    None => cannot(&m),
                })?;
        if let Some(m) = cx.failed.take() {
            return Err(cannot(&format!(
                "evaluating it fails ({m}), where TLC's printing stops"
            )));
        }
        if !cx
            .checks
            .iter()
            .all(|(code, _)| const_bool(code) == Some(true))
        {
            return Err(cannot(
                "evaluating it fails or depends on more than the state, where TLC's printing stops",
            ));
        }
        match v {
            V::C(c) => Ok(c),
            _ => Err(cannot(
                "its value depends on more than the state's variables",
            )),
        }
    }
}

/// How deep [`printed`] follows definitions, past which a value prints normalized
const PRINT_DEPTH: usize = 32;

/// The definition `name` names, past the cfg's substitution, when it takes no parameters
fn def_body<'a>(g: &Gen<'a>, name: &str) -> Option<&'a Ast> {
    let name = g.subst.get(name).map_or(name, String::as_str);
    g.defs
        .get(name)
        .filter(|d| d.params.is_empty())
        .map(|d| &d.body)
}

/// The expression of element `i` of the tuple `body` builds, when it builds one
fn element<'a>(g: &Gen<'a>, body: &'a Ast, i: usize) -> Option<&'a Ast> {
    let mut body = body;
    for _ in 0..PRINT_DEPTH {
        match body {
            Ast::Tuple(es) => return es.get(i),
            Ast::Ident(n) => body = def_body(g, n)?,
            _ => return None,
        }
    }
    None
}

/// `v`, the value of `body`, as TLC prints it without normalizing it: a record `body` builds
/// lists its fields in the order `body` does, and anything else prints normalized
fn printed(g: &Gen, body: &Ast, v: &CV, depth: usize) -> String {
    if depth > PRINT_DEPTH {
        return to_tlc_string(v);
    }
    match (body, v) {
        (Ast::Ident(n), _) => match def_body(g, n) {
            Some(b) => printed(g, b, v, depth + 1),
            None => to_tlc_string(v),
        },
        (Ast::Record(fs), CV::Rec(vals)) if fs.len() == vals.len() => {
            let fields: Option<Vec<String>> = fs
                .iter()
                .map(|(n, e)| {
                    let (_, x) = vals.iter().find(|(k, _)| k == n)?;
                    Some(format!("{n} |-> {}", printed(g, e, x, depth + 1)))
                })
                .collect();
            match fields {
                Some(fs) => format!("[{}]", fs.join(", ")),
                None => to_tlc_string(v),
            }
        }
        (Ast::Tuple(es), CV::Tup(xs)) if es.len() == xs.len() => {
            let xs: Vec<String> = es
                .iter()
                .zip(xs)
                .map(|(e, x)| printed(g, e, x, depth + 1))
                .collect();
            format!("<<{}>>", xs.join(", "))
        }
        _ => to_tlc_string(v),
    }
}
