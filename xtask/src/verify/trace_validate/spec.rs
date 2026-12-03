//! What the validator needs from the spec itself, read with `warpspec-syntax` rather than by
//! pattern-matching its text: the variables every state must give, the operators an action
//! name can call, the state predicate `P` of each `[]P` PROPERTY, which TLC checks as an
//! invariant, and a copy of the root module that the wrapper modules build on
//!
//! The wrapper copies the root module under its own name, with `TLC` added to its EXTENDS,
//! rather than extending it, so the root's `LOCAL` definitions stay in scope and a `[]P`
//! predicate that uses one means in the wrapper what it means in the spec

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::path::{Path, PathBuf};

use warpspec_syntax::ast::{DefKind, Expr, ExprKind, Module, Unit};
use warpspec_syntax::resolved::Level;
use warpspec_syntax::{Checked, Library, Range, check_file};

/// The module a level probe writes beside the TLC runs
const PROBE: &str = "_TV_Probe";
/// How many `A == B` aliases a PROPERTY is followed through
const MAX_ALIASES: usize = 16;

/// The root module's text around its name, to copy it under another one
#[derive(Clone, Debug, Default)]
struct RootCopy {
    /// From the opening dashes up to the module's name
    head: String,
    /// From after the name up to the closing `====`, with `TLC` extended
    tail: String,
}

/// The spec's variables, operators, boxed state predicates and root module
#[derive(Clone, Debug, Default)]
pub struct SpecInfo {
    /// Every variable in scope of the root module
    pub variables: BTreeSet<String>,
    /// Each operator in scope with its arity
    pub arities: BTreeMap<String, usize>,
    /// For each PROPERTY that is `[]e` (directly or through aliases) with `e` a state
    /// predicate, the text of `e`
    pub boxes: BTreeMap<String, String>,
    /// Each PROPERTY that is `[]e` but whose `e` cannot be written in the root module,
    /// such as one using a `LOCAL` definition of a module the root extends, with the reason
    pub opaque: BTreeMap<String, String>,
    root: RootCopy,
}

fn check(path: &Path, library: &Library) -> Result<Checked, String> {
    let checked = catch_unwind(AssertUnwindSafe(|| check_file(path, library)))
        .map_err(|_| format!("warpspec-syntax panicked on {}", path.display()))?;
    if !checked.accepted() {
        let first = checked
            .errors()
            .first()
            .map_or_else(|| "no message".to_string(), ToString::to_string);
        return Err(format!(
            "warpspec-syntax rejects {}: {first}",
            path.display()
        ));
    }
    Ok(checked)
}

/// The module named `name` in `module` or nested in it
fn find_module<'a>(module: &'a Module, name: &str) -> Option<&'a Module> {
    if &*module.name.name == name {
        return Some(module);
    }
    module.units.iter().find_map(|unit| match unit {
        Unit::Module(inner) => find_module(inner, name),
        _ => None,
    })
}

/// The body of the parameterless definition `name` in `module`
fn body<'a>(module: &'a Module, name: &str) -> Option<&'a Expr> {
    module.units.iter().find_map(|unit| match unit {
        Unit::Def(def) if &*def.name.name == name => match &def.kind {
            DefKind::Op { params, body } if params.is_empty() => Some(body),
            _ => None,
        },
        _ => None,
    })
}

fn unparen(expr: &Expr) -> &Expr {
    match &expr.kind {
        ExprKind::Paren(inner) => unparen(inner),
        _ => expr,
    }
}

/// `e` when `expr` is `[]e`, through parentheses
fn boxed(expr: &Expr) -> Option<&Expr> {
    match &unparen(expr).kind {
        ExprKind::Prefix(op, inner) if &*op.name == "[]" => Some(inner),
        _ => None,
    }
}

/// The byte offset of the char at SANY's 1-based `col` on `line`, and the offset just past it
fn char_at(line: &str, col: u32) -> Option<(usize, usize)> {
    let mut column = 0u32;
    for (at, ch) in line.char_indices() {
        // SANY counts UTF-16 units and moves a tab to the next multiple of 8
        for _ in 0..ch.len_utf16() {
            column += 1;
            if ch == '\t' {
                column -= 1;
                column += 8 - (column % 8);
            }
        }
        if column == col {
            return Some((at, at + ch.len_utf8()));
        }
    }
    None
}

/// The byte offsets in `text` that `range` covers
fn offsets(text: &str, range: Range) -> Option<(usize, usize)> {
    let lines: Vec<&str> = text.split('\n').collect();
    let line_start = |n: u32| -> Option<usize> {
        let k = usize::try_from(n).ok()?.checked_sub(1)?;
        lines.get(k)?;
        Some(lines[..k].iter().map(|l| l.len() + 1).sum())
    };
    let first = lines.get(usize::try_from(range.begin_line).ok()?.checked_sub(1)?)?;
    let last = lines.get(usize::try_from(range.end_line).ok()?.checked_sub(1)?)?;
    let (begin, _) = char_at(first, range.begin_col)?;
    let (_, end) = char_at(last, range.end_col)?;
    Some((
        line_start(range.begin_line)? + begin,
        line_start(range.end_line)? + end,
    ))
}

/// The source text `range` covers
fn slice(text: &str, range: Range) -> Option<String> {
    let (from, to) = offsets(text, range)?;
    text.get(from..to).map(str::to_string)
}

/// Splits the root module's text at its name, dropping the closing `====` and adding `TLC`
/// to its EXTENDS
fn root_copy(text: &str, module: &Module) -> Option<RootCopy> {
    let (start, end) = offsets(text, module.range)?;
    let (name_from, name_to) = offsets(text, module.name.range)?;
    let body_end = start + text.get(start..end)?.trim_end_matches('=').len();
    let has_tlc = module.extends.iter().any(|e| &*e.name == "TLC");
    let (insert_at, insert) = match module.extends.last() {
        _ if has_tlc => (name_to, String::new()),
        Some(last) => (offsets(text, last.range)?.1, ", TLC".to_string()),
        // after the line that names the module
        None => (
            name_to + text.get(name_to..)?.find('\n')?,
            "\nEXTENDS TLC".to_string(),
        ),
    };
    let mut tail = String::new();
    tail.push_str(text.get(name_to..insert_at)?);
    tail.push_str(&insert);
    tail.push_str(text.get(insert_at..body_end)?);
    Some(RootCopy {
        head: text.get(start..name_from)?.to_string(),
        tail,
    })
}

impl SpecInfo {
    /// The root module's text renamed `name`, with `TLC` extended and without its closing
    /// `====`, for a module that adds definitions to the spec
    pub fn module_head(&self, name: &str) -> String {
        format!("{}{name}{}\n", self.root.head, self.root.tail)
    }

    /// Reads `spec` with `library` after its own directory; `properties` are the config's,
    /// and `work` holds the probe modules that tell which `[]e` bodies are state predicates
    pub fn load(
        spec: &Path,
        library: &[PathBuf],
        properties: &[String],
        work: &Path,
    ) -> Result<Self, String> {
        let spec = std::path::absolute(spec).map_err(|e| format!("{}: {e}", spec.display()))?;
        let dir = spec.parent().unwrap_or(Path::new("/")).to_path_buf();
        let lib = Library::new(
            std::iter::once(dir)
                .chain(library.iter().cloned())
                .collect(),
        );
        let checked = check(&spec, &lib)?;
        let resolved = checked.spec().ok_or("warpspec-syntax resolved no spec")?;
        let root = resolved.root();
        let root_file = checked
            .sources()
            .iter()
            .find_map(|file| Some((file, find_module(&file.module, root.name())?)))
            .ok_or("the root module's source is missing")?;
        let copy = root_copy(&root_file.0.text, root_file.1)
            .ok_or("cannot locate the root module's text")?;
        let mut info = Self {
            variables: root.variables().into_iter().map(|v| v.name).collect(),
            arities: root
                .definitions()
                .map(|d| (d.name().to_string(), d.arity()))
                .collect(),
            boxes: BTreeMap::new(),
            opaque: BTreeMap::new(),
            root: copy,
        };

        // each property that is `[]e`, following `P == Q` aliases to the definition of Q
        let mut candidates = Vec::new();
        for name in properties {
            let mut current = name.clone();
            for _ in 0..MAX_ALIASES {
                let Some(def) = root.definition(&current) else {
                    break;
                };
                if def.source().is_some() || def.arity() != 0 {
                    break;
                }
                let Some(home) = def.defined_in() else {
                    break;
                };
                let Some((file, expr)) = checked.sources().iter().find_map(|file| {
                    let module = find_module(&file.module, home.name())?;
                    Some((file, body(module, &current)?))
                }) else {
                    break;
                };
                if let Some(inner) = boxed(expr) {
                    if let Some(text) = slice(&file.text, inner.range) {
                        candidates.push((name.clone(), text));
                    }
                    break;
                }
                match &unparen(expr).kind {
                    ExprKind::Name(id) => match id.simple() {
                        Some(next) => current = next.name.to_string(),
                        None => break,
                    },
                    _ => break,
                }
            }
        }

        // a probe per body tells whether it is state-level, as TLC needs for an invariant,
        // and whether it means the same in the root module
        fs::create_dir_all(work).map_err(|e| format!("creating {}: {e}", work.display()))?;
        let path = work.join(format!("{PROBE}.tla"));
        for (name, text) in candidates {
            let probe = format!("{}{PROBE}_Body == {text}\n====\n", info.module_head(PROBE));
            fs::write(&path, probe).map_err(|e| format!("writing {}: {e}", path.display()))?;
            let checked = match check(&path, &lib) {
                Ok(c) => c,
                Err(why) => {
                    info.opaque.insert(name, why);
                    continue;
                }
            };
            let level = checked
                .spec()
                .and_then(|s| s.root().definition(&format!("{PROBE}_Body")))
                .and_then(|d| d.level());
            if matches!(level, Some(Level::Constant | Level::State)) {
                info.boxes.insert(name, text);
            }
        }
        Ok(info)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reads_variables_arities_boxed_predicates_and_the_root_module() {
        let dir = tempfile::tempdir().expect("tempdir");
        let spec = dir.path().join("Box.tla");
        fs::write(
            &spec,
            "---- MODULE Box ----\nEXTENDS Naturals\nVARIABLES x, y\nInit == x = 0 /\\ y = 0\n\
             Next == x' = x + 1 /\\ y' = y\nStep(p,\n  q) == x' = p /\\ y' = q\nReset\n  == x' = 0 /\\ y' = y\n\
             LOCAL Small == x < 2\nEarly == [](Small)\nAlias == (Early)\nTabbed ==\t[]  ( x \\in {\"é\", 1} )\n\
             Live == []<>(x = 0)\nAct == [][x' > x]_x\n====\n",
        )
        .expect("write");
        let props: Vec<String> = ["Alias", "Tabbed", "Live", "Act"]
            .iter()
            .map(|s| s.to_string())
            .collect();
        let info = SpecInfo::load(&spec, &[], &props, &dir.path().join("work")).expect("loads");
        assert_eq!(info.variables.iter().collect::<Vec<_>>(), ["x", "y"]);
        assert_eq!(info.arities.get("Step"), Some(&2));
        assert_eq!(info.arities.get("Reset"), Some(&0));
        assert_eq!(
            info.boxes.iter().collect::<Vec<_>>(),
            [
                (&"Alias".to_string(), &"(Small)".to_string()),
                (&"Tabbed".to_string(), &"( x \\in {\"é\", 1} )".to_string()),
            ]
        );
        assert!(info.opaque.is_empty(), "{:?}", info.opaque);
        let head = info.module_head("_TV");
        assert!(
            head.starts_with("---- MODULE _TV ----\nEXTENDS Naturals, TLC\n"),
            "{head}"
        );
        assert!(head.contains("LOCAL Small == x < 2"));
        assert!(!head.contains("===="));
    }

    #[test]
    fn extends_tlc_once_even_without_an_extends_line() {
        let dir = tempfile::tempdir().expect("tempdir");
        let bare = dir.path().join("Bare.tla");
        fs::write(
            &bare,
            "---- MODULE Bare ----\nVARIABLE x\nInit == x = 0\n=====\n",
        )
        .expect("write");
        let info = SpecInfo::load(&bare, &[], &[], &dir.path().join("w1")).expect("loads");
        assert_eq!(
            info.module_head("_TV"),
            "---- MODULE _TV ----\nEXTENDS TLC\nVARIABLE x\nInit == x = 0\n\n"
        );
        let tlc = dir.path().join("Has.tla");
        fs::write(
            &tlc,
            "---- MODULE Has ----\nEXTENDS TLC, Naturals\nVARIABLE x\n====",
        )
        .expect("write");
        let info = SpecInfo::load(&tlc, &[], &[], &dir.path().join("w2")).expect("loads");
        assert_eq!(
            info.module_head("_TV"),
            "---- MODULE _TV ----\nEXTENDS TLC, Naturals\nVARIABLE x\n\n"
        );
    }
}
