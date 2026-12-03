//! A TLA+ front end in Rust, with no Java at run time: a port of SANY, the parser and
//! semantic analyzer of the TLA+ tools
//!
//! [`parse`] turns one module's text into its [`ast::Module`], or returns the first lexical or
//! syntax error. [`check_file`] loads a root module and every module it extends or
//! instantiates, resolves names, checks arities and levels as SANY does, and returns a
//! [`Checked`] spec or the errors SANY would report. [`Checked::dump`] renders the root
//! module's semantic graph in the normalized form the SANY parity harness
//! (`cargo xtask verify sany-parity`) compares against SANY's XML exporter
//!
//! For a model checker, [`Checked::spec`] reads an accepted spec's resolved modules,
//! definitions, instances and levels ([`resolved`]), [`Checked::sources`] gives the parsed
//! files it loaded, [`lower`] turns a parsed module into the desugared expression tree the
//! generator evaluates, and [`cfg`](mod@cfg) parses TLC's model configs

pub mod ast;
pub mod cfg;
mod diag;
mod dump;
mod lexer;
pub mod lower;
mod ops;
mod parser;
pub mod resolved;
mod sema;

use std::borrow::Cow;
use std::path::{Path, PathBuf};

pub use diag::{Diagnostic, Phase, Range};
pub use sema::load::SourceFile;

/// Parses the text of one module (and any modules nested in it) into a syntax tree
///
/// `module` names the module in the returned error, usually the file's stem. Text before the
/// module header and after the closing `====` is ignored, as SANY ignores it
pub fn parse(module: &str, src: &str) -> Result<ast::Module, Diagnostic> {
    parser::parse(src)
        .map_err(|err| Diagnostic::new(err.phase, module.to_owned(), err.range, err.message))
}

/// The names TLC interns for the spec in `path`, in the order it interns them, which is the
/// order it sorts strings and model values in, and so a record's fields. SANY's built-in
/// operators' names come first. Then come the identifiers and keywords of each file, as
/// SANY's lexer reads them, in the order SANY parses the files; TLC loads `_TLCTrace` and the
/// modules it extends with every spec, as though the root module extended it last. Then
/// comes the name SANY gives a LAMBDA as its semantic pass starts, and then the string values
/// of each file as that pass creates them, dependencies first and the root module last.
/// Comments and text outside a file's modules are skipped, and a name is listed at each use;
/// empty when the spec does not load
pub fn tlc_interned_names(path: &Path, library: &Library) -> Vec<String> {
    let Ok(files) = sema::load::load_for_tlc(path, library) else {
        return Vec::new();
    };
    let lexed: Vec<(usize, Vec<String>, Vec<String>)> = files
        .iter()
        .map(|f| {
            let (idents, strings) = file_names(&f.text);
            (f.parsed, idents, strings)
        })
        .collect();
    let mut by_parse: Vec<&(usize, Vec<String>, Vec<String>)> = lexed.iter().collect();
    by_parse.sort_by_key(|(parsed, _, _)| *parsed);
    SANY_BUILT_INS
        .iter()
        .map(|n| n.to_string())
        .chain(
            by_parse
                .iter()
                .flat_map(|(_, idents, _)| idents.iter().cloned()),
        )
        // the semantic pass interns its own name for a LAMBDA before any string value
        .chain(std::iter::once("LAMBDA".to_string()))
        .chain(
            lexed
                .iter()
                .flat_map(|(_, _, strings)| strings.iter().cloned()),
        )
        .collect()
}

/// The names of SANY's built-in operators that are words, which it interns before reading any
/// spec (`BuiltInOperators`)
const SANY_BUILT_INS: &[&str] = &[
    "STRING",
    "FALSE",
    "TRUE",
    "BOOLEAN",
    "SUBSET",
    "UNION",
    "DOMAIN",
    "ENABLED",
    "UNCHANGED",
];

/// A file's identifiers and string values in text order, between its first module's start
/// and its last module's end
fn file_names(src: &str) -> (Vec<String>, Vec<String>) {
    let lexed = lexer::lex(src);
    let toks = &lexed.tokens;
    let first = toks.iter().position(|t| t.kind == lexer::Tk::BeginModule);
    let last = toks.iter().rposition(|t| t.kind == lexer::Tk::EndModule);
    let (Some(first), Some(last)) = (first, last) else {
        return (Vec::new(), Vec::new());
    };
    let (mut idents, mut strings) = (Vec::new(), Vec::new());
    for t in &toks[first..last] {
        let text = t.text(src);
        match t.kind {
            lexer::Tk::Str => strings.push(parser::unescape_str(text)),
            // an identifier or a keyword, which SANY's lexer interns alike
            _ if text.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_')
                && text.chars().all(|c| c.is_ascii_alphanumeric() || c == '_') =>
            {
                idents.push(text.to_string());
            }
            _ => {}
        }
    }
    (idents, strings)
}

/// Where modules named by EXTENDS and INSTANCE are looked up: the root module's own
/// directory, then the library's directories in order, then its in-memory modules, then the
/// standard modules built into this crate
#[derive(Clone, Debug, Default)]
pub struct Library {
    dirs: Vec<PathBuf>,
    modules: Vec<(String, Cow<'static, str>)>,
}

impl Library {
    /// A search path of these directories, tried in order
    pub fn new(dirs: Vec<PathBuf>) -> Self {
        Self {
            dirs,
            modules: Vec::new(),
        }
    }

    /// This library with the module `name` whose text is `source`, found when no directory
    /// holds `name.tla`, ahead of a standard module of the same name; a module added twice
    /// keeps its first text
    pub fn with_module(
        mut self,
        name: impl Into<String>,
        source: impl Into<Cow<'static, str>>,
    ) -> Self {
        self.modules.push((name.into(), source.into()));
        self
    }

    /// The directories, in search order
    pub fn dirs(&self) -> &[PathBuf] {
        &self.dirs
    }

    /// The in-memory modules' names and texts, in the order added
    pub fn modules(&self) -> impl Iterator<Item = (&str, &str)> {
        self.modules
            .iter()
            .map(|(name, src)| (name.as_str(), src.as_ref()))
    }
}

/// The result of checking one root module
#[derive(Debug)]
pub struct Checked {
    root: String,
    diagnostics: Vec<Diagnostic>,
    warnings: Vec<Diagnostic>,
    dump: Option<Vec<String>>,
    sources: Vec<SourceFile>,
    /// The semantic graph and each file's module node in analysis order, when accepted
    resolved: Option<(sema::graph::Graph, Vec<sema::graph::NodeId>)>,
}

impl Checked {
    /// The root module's name: the file's stem
    pub fn root(&self) -> &str {
        &self.root
    }

    /// Whether SANY would accept the spec: no lexical, syntax, semantic or level errors
    pub fn accepted(&self) -> bool {
        self.diagnostics.is_empty()
    }

    /// The errors, in the order they were found
    pub fn errors(&self) -> &[Diagnostic] {
        &self.diagnostics
    }

    /// The warnings, which do not make SANY reject a spec
    pub fn warnings(&self) -> &[Diagnostic] {
        &self.warnings
    }

    /// The root module's semantic graph as sorted entry lines (see the `dump` module for the
    /// format), or `None` when the spec was rejected
    pub fn dump(&self) -> Option<&[String]> {
        self.dump.as_deref()
    }

    /// The resolved spec, or `None` when it was rejected
    pub fn spec(&self) -> Option<resolved::Spec<'_>> {
        self.resolved
            .as_ref()
            .map(|(graph, modules)| resolved::Spec::new(graph, modules))
    }

    /// The parsed files the spec loaded, in the order SANY analyzes them (dependencies first,
    /// the root file last); empty when loading failed
    pub fn sources(&self) -> &[SourceFile] {
        &self.sources
    }
}

/// Parses and checks the module in `path` and every module it extends or instantiates
pub fn check_file(path: &Path, library: &Library) -> Checked {
    sema::check(path, library)
}
