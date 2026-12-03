//! Splits a TLC config into the sections the trace validator keeps, rewrites or drops

use std::collections::BTreeSet;

/// How the config gives the behavior: `INIT` and `NEXT`, or a `SPECIFICATION` formula
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Behavior {
    InitNext { init: String, next: String },
    Specification(String),
}

/// The parts of a TLC config the validator needs
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TlcCfg {
    /// Each `CONSTANT`/`CONSTANTS` section's body, verbatim
    pub constants: Vec<String>,
    /// Every constant the config assigns or substitutes (`c = v`, `c <- d`)
    pub assigned: BTreeSet<String>,
    pub behavior: Behavior,
    /// `INVARIANT` names in config order
    pub invariants: Vec<String>,
    /// `PROPERTY` names in config order
    pub properties: Vec<String>,
    /// `CONSTRAINT` names in config order
    pub constraints: Vec<String>,
    /// `ACTION_CONSTRAINT` names in config order
    pub action_constraints: Vec<String>,
}

const KEYWORDS: &[&str] = &[
    "CONSTANT",
    "CONSTANTS",
    "INIT",
    "NEXT",
    "SPECIFICATION",
    "INVARIANT",
    "INVARIANTS",
    "PROPERTY",
    "PROPERTIES",
    "CONSTRAINT",
    "CONSTRAINTS",
    "ACTION_CONSTRAINT",
    "ACTION_CONSTRAINTS",
    "SYMMETRY",
    "VIEW",
    "ALIAS",
    "CHECK_DEADLOCK",
    "POSTCONDITION",
];

#[derive(Debug, PartialEq, Eq)]
enum Token<'a> {
    Word(&'a str),
    Other(&'a str),
}

/// Splits `text` into words (identifiers and numbers) and other tokens, with the byte offset
/// of each, skipping whitespace, `\*` line comments, nested `(* *)` comments and strings;
/// comments are scanned as bytes, since they may hold any text
fn tokens(text: &str) -> Vec<(usize, Token<'_>)> {
    let b = text.as_bytes();
    let mut out = Vec::new();
    let mut i = 0;
    while i < b.len() {
        let c = b[i];
        if c.is_ascii_whitespace() {
            i += 1;
        } else if b[i..].starts_with(b"\\*") {
            while i < b.len() && b[i] != b'\n' {
                i += 1;
            }
        } else if b[i..].starts_with(b"(*") {
            let mut depth = 0usize;
            while i < b.len() {
                if b[i..].starts_with(b"(*") {
                    depth += 1;
                    i += 2;
                } else if b[i..].starts_with(b"*)") {
                    depth -= 1;
                    i += 2;
                    if depth == 0 {
                        break;
                    }
                } else {
                    i += 1;
                }
            }
        } else if c == b'"' {
            let start = i;
            i += 1;
            while i < b.len() && b[i] != b'"' {
                i += if b[i] == b'\\' { 2 } else { 1 };
            }
            i = (i + 1).min(b.len());
            out.push((start, Token::Other(&text[start..i])));
        } else if c.is_ascii_alphanumeric() || c == b'_' {
            let start = i;
            while i < b.len() && (b[i].is_ascii_alphanumeric() || b[i] == b'_') {
                i += 1;
            }
            out.push((start, Token::Word(&text[start..i])));
        } else {
            let start = i;
            // `<-` is one token, as is a multi-byte character
            i += if b[i..].starts_with(b"<-") {
                2
            } else {
                text[i..].chars().next().map_or(1, char::len_utf8)
            };
            out.push((start, Token::Other(&text[start..i])));
        }
    }
    out
}

/// Parses a TLC config; an `Err` says what it lacks
pub fn parse_cfg(text: &str) -> Result<TlcCfg, String> {
    let toks = tokens(text);
    // each section: its keyword and the index range of the tokens after it
    let mut sections: Vec<(&str, usize, usize)> = Vec::new();
    for (k, (_, tok)) in toks.iter().enumerate() {
        if let Token::Word(w) = tok
            && KEYWORDS.contains(w)
        {
            if let Some(last) = sections.last_mut() {
                last.2 = k;
            }
            sections.push((w, k + 1, toks.len()));
        }
    }

    let words = |from: usize, to: usize| -> Vec<String> {
        toks[from..to]
            .iter()
            .filter_map(|(_, t)| match t {
                Token::Word(w) => Some((*w).to_string()),
                Token::Other(_) => None,
            })
            .collect()
    };
    let mut cfg = TlcCfg {
        constants: Vec::new(),
        assigned: BTreeSet::new(),
        behavior: Behavior::Specification(String::new()),
        invariants: Vec::new(),
        properties: Vec::new(),
        constraints: Vec::new(),
        action_constraints: Vec::new(),
    };
    let (mut init, mut next, mut spec) = (None, None, None);
    for &(kw, from, to) in &sections {
        match kw {
            "CONSTANT" | "CONSTANTS" => {
                let start = toks.get(from).map_or(text.len(), |t| t.0);
                let end = toks.get(to).map_or(text.len(), |t| t.0);
                cfg.constants.push(text[start.min(end)..end].to_string());
                for pair in toks[from..to].windows(2) {
                    if let [(_, Token::Word(name)), (_, Token::Other("=" | "<-"))] = pair {
                        cfg.assigned.insert((*name).to_string());
                    }
                }
            }
            "INIT" => init = words(from, to).into_iter().next(),
            "NEXT" => next = words(from, to).into_iter().next(),
            "SPECIFICATION" => spec = words(from, to).into_iter().next(),
            "INVARIANT" | "INVARIANTS" => cfg.invariants.extend(words(from, to)),
            "PROPERTY" | "PROPERTIES" => cfg.properties.extend(words(from, to)),
            "CONSTRAINT" | "CONSTRAINTS" => cfg.constraints.extend(words(from, to)),
            "ACTION_CONSTRAINT" | "ACTION_CONSTRAINTS" => {
                cfg.action_constraints.extend(words(from, to));
            }
            _ => {}
        }
    }
    cfg.behavior = match (init, next, spec) {
        (_, _, Some(spec)) => Behavior::Specification(spec),
        (Some(init), Some(next), None) => Behavior::InitNext { init, next },
        _ => return Err("the config has neither SPECIFICATION nor INIT and NEXT".into()),
    };
    Ok(cfg)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn splits_sections_across_lines_and_comments() {
        let cfg = parse_cfg(
            "\\* a comment naming INIT\nCONSTANTS Procs = {p1, p2} (* INVARIANT Bad *)\n  N = 3\n  F <- Def\n\
             INIT Init NEXT Next\nINVARIANTS TypeOK\n Safe\nPROPERTY Live\nCONSTRAINT Bound\n\
             SYMMETRY Perms\nCHECK_DEADLOCK FALSE\n",
        )
        .expect("parses");
        assert_eq!(
            cfg.behavior,
            Behavior::InitNext {
                init: "Init".into(),
                next: "Next".into()
            }
        );
        assert_eq!(cfg.invariants, ["TypeOK", "Safe"]);
        assert_eq!(cfg.properties, ["Live"]);
        assert_eq!(cfg.constraints, ["Bound"]);
        assert_eq!(cfg.assigned.iter().collect::<Vec<_>>(), ["F", "N", "Procs"]);
        assert_eq!(cfg.constants.len(), 1);
        assert!(cfg.constants[0].starts_with("Procs = {p1, p2}"));
        assert!(cfg.constants[0].contains("F <- Def"));
        assert!(!cfg.constants[0].contains("INIT"));
    }

    #[test]
    fn skips_comments_holding_multibyte_text() {
        let cfg =
            parse_cfg("(* café ☕ *)\n\\* naïve\nINIT Init\nNEXT Next\nINVARIANT Inv (* é *)\n")
                .expect("parses");
        assert_eq!(cfg.invariants, ["Inv"]);
    }

    #[test]
    fn prefers_specification_and_requires_a_behavior() {
        let cfg = parse_cfg("SPECIFICATION Spec\nPROPERTY P").expect("parses");
        assert_eq!(cfg.behavior, Behavior::Specification("Spec".into()));
        assert!(parse_cfg("INVARIANT Inv").is_err());
    }
}
