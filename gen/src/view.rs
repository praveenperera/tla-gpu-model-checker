//! TLC's `-view`: each counterexample state printed as the cfg's VIEW of it rather than its
//! variables (`TLCStateMut.toString`)
//!
//! TLC prints the VIEW's value through its body (`OpApplNode.toString(IValue)`): a tuple with
//! as many elements as the body has parameters (SANY's `allParams`, the constants and
//! variables it reads, directly or through the definitions it uses) prints one line
//! `/\ p = v` per parameter, the parameters in the order of the variables, the tuple's
//! elements in its own order; any other value prints as itself on one line, without the
//! newline that ends a state's lines, so no blank line follows it

use std::collections::BTreeMap;
use std::rc::Rc;

use serde_json::{Value, json};
use warpspec_syntax::lower::Def;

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
        // other name, so the set keeps one of those
        let mut ranked: Vec<(Option<usize>, &String)> = all_params
            .iter()
            .map(|p| (vars.iter().position(|v| v == p), p))
            .collect();
        ranked.sort();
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
        match &v {
            CV::Tup(xs) if xs.len() == self.params => Ok(self
                .lines
                .iter()
                .zip(xs)
                .map(|(p, x)| format!("/\\ {p} = {}\n", to_tlc_string(x)))
                .collect()),
            _ => Ok(to_tlc_string(&v)),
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
