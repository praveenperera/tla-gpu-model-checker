//! What the validator needs from the spec itself, read with `warpspec-syntax` rather than by
//! pattern-matching its text: the variables every state must give, the operators an action
//! name can call, and the state predicate `P` of each `[]P` PROPERTY, which TLC checks as an
//! invariant

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::path::{Path, PathBuf};

use warpspec_syntax::ast::{DefKind, Expr, ExprKind, Module, Unit};
use warpspec_syntax::resolved::Level;
use warpspec_syntax::{Checked, Library, Range, check_file};

/// The module a level probe writes beside the TLC runs
const PROBE: &str = "_TV_Probe";

/// The spec's variables, operators and boxed state predicates
#[derive(Clone, Debug, Default)]
pub struct SpecInfo {
    /// Every variable in scope of the root module
    pub variables: BTreeSet<String>,
    /// Each operator in scope with its arity
    pub arities: BTreeMap<String, usize>,
    /// For each PROPERTY `P == []e` whose `e` is a state predicate, the text of `e`
    pub boxes: BTreeMap<String, String>,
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

/// `e` when `expr` is `[]e`, through parentheses
fn boxed(expr: &Expr) -> Option<&Expr> {
    match &expr.kind {
        ExprKind::Paren(inner) => boxed(inner),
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

/// The source text `range` covers
fn slice(text: &str, range: Range) -> Option<String> {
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
    let from = line_start(range.begin_line)? + begin;
    let to = line_start(range.end_line)? + end;
    text.get(from..to).map(str::to_string)
}

impl SpecInfo {
    /// Reads `spec` with `library` after its own directory; `properties` are the config's,
    /// and `work` holds the probe module that tells which `[]e` bodies are state predicates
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
        let mut info = Self {
            variables: root.variables().into_iter().map(|v| v.name).collect(),
            arities: root
                .definitions()
                .map(|d| (d.name().to_string(), d.arity()))
                .collect(),
            boxes: BTreeMap::new(),
        };

        // each `P == []e` defined in a module the root extends, so `e` means the same in a
        // module extending the root
        let mut candidates = Vec::new();
        for name in properties {
            let Some(def) = root.definition(name) else {
                continue;
            };
            if def.source().is_some() || def.arity() != 0 {
                continue;
            }
            let Some(home) = def.defined_in() else {
                continue;
            };
            let found = checked.sources().iter().find_map(|file| {
                let module = find_module(&file.module, home.name())?;
                let inner = boxed(body(module, name)?)?;
                slice(&file.text, inner.range)
            });
            if let Some(text) = found {
                candidates.push((name.clone(), text));
            }
        }
        if candidates.is_empty() {
            return Ok(info);
        }

        // a probe module tells which bodies are state-level, as TLC needs for an invariant
        fs::create_dir_all(work).map_err(|e| format!("creating {}: {e}", work.display()))?;
        let module_name = spec
            .file_stem()
            .and_then(|s| s.to_str())
            .ok_or("the spec has no module name")?;
        let mut probe = format!("---- MODULE {PROBE} ----\nEXTENDS {module_name}\n");
        for (k, (_, text)) in candidates.iter().enumerate() {
            probe.push_str(&format!("{PROBE}_{k} == {text}\n"));
        }
        probe.push_str("====\n");
        let path = work.join(format!("{PROBE}.tla"));
        fs::write(&path, probe).map_err(|e| format!("writing {}: {e}", path.display()))?;
        let checked = check(&path, &lib)?;
        let resolved = checked.spec().ok_or("warpspec-syntax resolved no probe")?;
        let root = resolved.root();
        for (k, (name, text)) in candidates.into_iter().enumerate() {
            let level = root
                .definition(&format!("{PROBE}_{k}"))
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
    fn reads_variables_arities_and_boxed_state_predicates() {
        let dir = tempfile::tempdir().expect("tempdir");
        let spec = dir.path().join("Box.tla");
        fs::write(
            &spec,
            "---- MODULE Box ----\nEXTENDS Naturals\nVARIABLES x, y\nInit == x = 0 /\\ y = 0\n\
             Next == x' = x + 1 /\\ y' = y\nStep(p,\n  q) == x' = p /\\ y' = q\nReset\n  == x' = 0 /\\ y' = y\n\
             Early == [](x < 2)\nTabbed ==\t[]  ( x \\in {\"é\", 1} )\nLive == []<>(x = 0)\nAct == [][x' > x]_x\n====\n",
        )
        .expect("write");
        let props: Vec<String> = ["Early", "Tabbed", "Live", "Act"]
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
                (&"Early".to_string(), &"(x < 2)".to_string()),
                (&"Tabbed".to_string(), &"( x \\in {\"é\", 1} )".to_string()),
            ]
        );
    }
}
