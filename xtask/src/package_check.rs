//! `cargo xtask package-check`: whether each workspace crate would build from its own
//! `cargo package` tarball, with nothing from the rest of the repository around it.
//!
//! A crate passes when every internal path dependency also names a version, every source
//! file the tarball compiles includes only files inside the tarball, and the files stay
//! under crates.io's upload limit. Blockers the final rename and fold will remove are listed
//! in [`KNOWN_BLOCKERS`]; the check fails on a blocker that is not listed and on a listed
//! one that no longer occurs, so the list only shrinks

use std::collections::BTreeSet;
use std::fmt;
use std::io::Write;
use std::path::{Component, Path, PathBuf};

use color_eyre::eyre::{Context, Result, bail, eyre};
use flate2::Compression;
use flate2::write::GzEncoder;
use serde::Deserialize;

use crate::util;

/// crates.io refuses a `.crate` file, the gzipped tarball, larger than this
pub const CRATES_IO_LIMIT: u64 = 10 << 20;

/// Out-of-crate includes left for the final rename and fold, as (crate, source file
/// relative to the crate, included path as written). Folding the backends into the
/// single `warpspec` crate puts model/ and host/'s shared files inside one crate root
pub const KNOWN_BLOCKERS: &[(&str, &str, &str)] = &[
    ("warpspec-cuda", "src/lib.rs", "../../host/src/memory.rs"),
    ("warpspec-cuda", "src/lib.rs", "../../model/cset.rs"),
    ("warpspec-cuda", "src/spill.rs", "../../model/spill.rs"),
    ("warpspec-metal", "src/lib.rs", "../../model/cset.rs"),
    ("warpspec-metal", "src/lib.rs", "../../host/src/memory.rs"),
    // the CLI depends on the unpackaged tla-gpu-host, so it keeps plain path dependencies
    // until the fold makes it the one published crate
    ("warpspec", "Cargo.toml", "tla-gpu-host"),
    ("warpspec", "Cargo.toml", "warpspec-cranelift"),
    ("warpspec", "Cargo.toml", "warpspec-cuda"),
    ("warpspec", "Cargo.toml", "warpspec-intern"),
    ("warpspec", "Cargo.toml", "warpspec-lir"),
    ("warpspec", "Cargo.toml", "warpspec-metal"),
    ("warpspec", "Cargo.toml", "warpspec-modules"),
    ("warpspec", "Cargo.toml", "warpspec-pcal"),
    ("warpspec", "Cargo.toml", "warpspec-syntax"),
    ("warpspec", "Cargo.toml", "warpspec-trace"),
];

/// Why a crate's tarball would not build on its own
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum Blocker {
    /// A source file includes a path outside the crate root
    OutsideCrate {
        /// The including file, relative to the crate root
        file: PathBuf,
        /// The line it is on, from 1
        line: usize,
        /// The included path as written
        target: String,
    },
    /// Test or example code includes a path outside the tarball: the crate builds, but its
    /// tests do not run from the tarball alone
    TestOnly {
        /// The including file, relative to the crate root
        file: PathBuf,
        /// The line it is on, from 1
        line: usize,
        /// The included path as written
        target: String,
    },
    /// A source file includes a path inside the crate that the tarball leaves out
    NotPackaged {
        /// The including file, relative to the crate root
        file: PathBuf,
        /// The line it is on, from 1
        line: usize,
        /// The included path as written
        target: String,
    },
    /// A path dependency with no version, which `cargo package` refuses
    Unversioned {
        /// The dependency's package name
        dependency: String,
    },
    /// The gzipped tarball of the listed files passes crates.io's limit
    TooLarge {
        /// Its size in bytes
        bytes: u64,
    },
}

impl Blocker {
    /// The key [`KNOWN_BLOCKERS`] lists this blocker under, if it is one that list can hold
    fn known_key(&self) -> Option<(String, String)> {
        match self {
            Self::OutsideCrate { file, target, .. } => {
                Some((file.display().to_string(), target.clone()))
            }
            Self::Unversioned { dependency } => Some(("Cargo.toml".to_owned(), dependency.clone())),
            Self::TestOnly { .. } | Self::NotPackaged { .. } | Self::TooLarge { .. } => None,
        }
    }
}

impl fmt::Display for Blocker {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::OutsideCrate { file, line, target } => write!(
                f,
                "{}:{line} includes {target}, outside the crate",
                file.display()
            ),
            Self::NotPackaged { file, line, target } => write!(
                f,
                "{}:{line} includes {target}, which the package leaves out",
                file.display()
            ),
            Self::TestOnly { file, line, target } => write!(
                f,
                "{}:{line} (test code) includes {target}, outside the package",
                file.display()
            ),
            Self::Unversioned { dependency } => {
                write!(f, "path dependency {dependency} has no version")
            }
            Self::TooLarge { bytes } => write!(
                f,
                "the files pack to {bytes} bytes, over crates.io's {CRATES_IO_LIMIT}"
            ),
        }
    }
}

/// One crate's result
#[derive(Debug)]
pub struct CrateReport {
    /// The package name
    pub name: String,
    /// The size in bytes of the gzipped tarball of the packaged files
    pub bytes: u64,
    /// How many files the tarball holds
    pub files: usize,
    /// Everything that keeps the tarball from building on its own
    pub blockers: Vec<Blocker>,
}

#[derive(Deserialize)]
struct Metadata {
    packages: Vec<Package>,
    workspace_members: Vec<String>,
}

#[derive(Deserialize)]
struct Package {
    id: String,
    name: String,
    manifest_path: PathBuf,
    dependencies: Vec<Dependency>,
}

#[derive(Debug, Deserialize)]
struct Dependency {
    name: String,
    req: String,
    path: Option<PathBuf>,
    /// `None` for a normal dependency
    kind: Option<DependencyKind>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Deserialize)]
#[serde(rename_all = "lowercase")]
enum DependencyKind {
    Dev,
    Build,
}

/// The path dependencies `cargo package` refuses for having no version. It drops a
/// path-only dev dependency from the published manifest instead
fn unversioned(dependencies: &[Dependency]) -> Vec<Blocker> {
    dependencies
        .iter()
        .filter(|d| d.path.is_some() && d.req == "*" && d.kind != Some(DependencyKind::Dev))
        .map(|d| Blocker::Unversioned {
            dependency: d.name.clone(),
        })
        .collect()
}

/// Checks every workspace member, prints a line per crate and per blocker, and returns
/// whether the blockers match [`KNOWN_BLOCKERS`] exactly. `verbose` also lists each test
/// include that reaches outside its package
pub fn run(root: &Path, verbose: bool) -> Result<bool> {
    let reports = check_workspace(root)?;
    let mut ok = true;
    let mut seen = BTreeSet::new();
    for report in &reports {
        println!(
            "{}: {} files, {} KiB packed",
            report.name,
            report.files,
            report.bytes.div_ceil(1024)
        );
        let (tests, blockers): (Vec<&Blocker>, Vec<&Blocker>) = report
            .blockers
            .iter()
            .partition(|b| matches!(b, Blocker::TestOnly { .. }));
        if !tests.is_empty() {
            // the crate still builds; only `cargo test` from the tarball needs the repository
            println!(
                "  {} test or example includes reach outside the package (--verbose lists them)",
                tests.len()
            );
            if verbose {
                for blocker in tests {
                    println!("    {blocker}");
                }
            }
        }
        for blocker in blockers {
            let known = blocker.known_key().filter(|(file, target)| {
                KNOWN_BLOCKERS
                    .iter()
                    .any(|&(c, f, t)| c == report.name && f == file && t == target)
            });
            match known {
                Some((file, target)) => {
                    println!("  known: {blocker}");
                    seen.insert((report.name.clone(), file, target));
                }
                None => {
                    println!("  BLOCKER: {blocker}");
                    ok = false;
                }
            }
        }
    }
    for &(name, file, target) in KNOWN_BLOCKERS {
        let key = (name.to_owned(), file.to_owned(), target.to_owned());
        if !seen.contains(&key) {
            println!("stale known blocker, remove it from KNOWN_BLOCKERS: {name} {file} {target}");
            ok = false;
        }
    }
    Ok(ok)
}

/// Each workspace member's report, in name order
pub fn check_workspace(root: &Path) -> Result<Vec<CrateReport>> {
    let output = util::cargo()
        .args(["metadata", "--no-deps", "--format-version", "1"])
        .current_dir(root)
        .output()
        .wrap_err("running cargo metadata")?;
    if !output.status.success() {
        bail!(
            "cargo metadata failed: {}",
            String::from_utf8_lossy(&output.stderr)
        );
    }
    let metadata: Metadata =
        serde_json::from_slice(&output.stdout).wrap_err("parsing cargo metadata")?;
    let members: BTreeSet<&str> = metadata
        .workspace_members
        .iter()
        .map(String::as_str)
        .collect();
    let mut reports = metadata
        .packages
        .iter()
        .filter(|p| members.contains(p.id.as_str()))
        .map(|p| check_crate(root, p))
        .collect::<Result<Vec<_>>>()?;
    reports.sort_by(|a, b| a.name.cmp(&b.name));
    Ok(reports)
}

fn check_crate(root: &Path, package: &Package) -> Result<CrateReport> {
    let dir = package
        .manifest_path
        .parent()
        .ok_or_else(|| eyre!("{} has no directory", package.manifest_path.display()))?;
    let listed = list_files(root, &package.name)?;

    let mut blockers = unversioned(&package.dependencies);

    let bytes = packed_size(dir, &root.join("Cargo.lock"), &listed)?;
    if bytes > CRATES_IO_LIMIT {
        blockers.push(Blocker::TooLarge { bytes });
    }

    for file in listed.iter().filter(|f| is_rust(f)) {
        let Ok(text) = std::fs::read_to_string(dir.join(file)) else {
            continue;
        };
        blockers.extend(include_blockers(file, &text, &listed));
    }
    blockers.sort();
    blockers.dedup();

    Ok(CrateReport {
        name: package.name.clone(),
        bytes,
        files: listed.len(),
        blockers,
    })
}

/// The size of the gzipped tarball of `listed`, the files under `dir`. Cargo generates
/// three of them: Cargo.toml.orig is the manifest, the normalized Cargo.toml is counted as
/// the manifest again, Cargo.lock as `lock` (the workspace's, a superset of the crate's)
/// and .cargo_vcs_info.json is left out. This is a few KiB from what `cargo package`
/// writes, which needs a crate's dependencies published first
fn packed_size(dir: &Path, lock: &Path, listed: &BTreeSet<PathBuf>) -> Result<u64> {
    let mut archive = tar::Builder::new(GzEncoder::new(
        CountingSink::default(),
        Compression::default(),
    ));
    for file in listed {
        let source = match file.to_str() {
            Some("Cargo.toml.orig") => dir.join("Cargo.toml"),
            Some("Cargo.lock") if !dir.join("Cargo.lock").is_file() => lock.to_path_buf(),
            _ => dir.join(file),
        };
        if !source.is_file() {
            continue;
        }
        archive
            .append_path_with_name(&source, file)
            .wrap_err_with(|| format!("archiving {}", source.display()))?;
    }
    let sink = archive.into_inner()?.finish()?;
    Ok(sink.0)
}

/// A writer that keeps only the number of bytes written to it
#[derive(Default)]
struct CountingSink(u64);

impl Write for CountingSink {
    fn write(&mut self, buf: &[u8]) -> std::io::Result<usize> {
        self.0 += buf.len() as u64;
        Ok(buf.len())
    }

    fn flush(&mut self) -> std::io::Result<()> {
        Ok(())
    }
}

fn is_rust(file: &Path) -> bool {
    file.extension().is_some_and(|e| e == "rs")
}

/// The files `cargo package` would put in `name`'s tarball, relative to its root
fn list_files(root: &Path, name: &str) -> Result<BTreeSet<PathBuf>> {
    let output = util::cargo()
        .args(["package", "--list", "--allow-dirty", "-p", name])
        .current_dir(root)
        .output()
        .wrap_err_with(|| format!("running cargo package --list -p {name}"))?;
    if !output.status.success() {
        bail!(
            "cargo package --list -p {name} failed: {}",
            String::from_utf8_lossy(&output.stderr)
        );
    }
    Ok(String::from_utf8_lossy(&output.stdout)
        .lines()
        .filter(|l| !l.is_empty())
        .map(PathBuf::from)
        .collect())
}

/// The includes in `text`, the source of the packaged file `file`, that point outside the
/// crate or at a file `listed` leaves out. Covers `#[path]`, `include!`, `include_str!`
/// and `include_bytes!` with a literal path (plain or raw string), and a string starting
/// with `..` in the statement that names `CARGO_MANIFEST_DIR`. An item under
/// `#[cfg(test)]` is test code up to the end of that item
pub fn include_blockers(file: &Path, text: &str, listed: &BTreeSet<PathBuf>) -> Vec<Blocker> {
    let base = file.parent().unwrap_or(Path::new(""));
    let test_file = is_test_file(file);
    let tokens = tokenize(text);
    let mut scope = TestScope::default();
    let mut manifest_dir = false;
    let mut out = Vec::new();

    for (index, token) in tokens.iter().enumerate() {
        let in_test = test_file || scope.in_test();
        let at = |offset: usize| tokens.get(index + offset).map(|t| &t.kind);
        let blocker = |target: &str, line: usize, inside_crate: bool| {
            let file = file.to_path_buf();
            let target = target.to_owned();
            match (in_test, inside_crate) {
                (true, false) => Some(Blocker::TestOnly { file, line, target }),
                (false, false) => Some(Blocker::OutsideCrate { file, line, target }),
                (false, true) => Some(Blocker::NotPackaged { file, line, target }),
                (true, true) => None,
            }
        };

        // `#[path = "..."]` and `include*!("...")`
        let included = match (&token.kind, at(1), at(2), at(3)) {
            (
                Kind::Punct('#'),
                Some(Kind::Punct('[')),
                Some(Kind::Ident(id)),
                Some(Kind::Punct('=')),
            ) if id == "path" => tokens.get(index + 4),
            (Kind::Ident(id), Some(Kind::Punct('!')), Some(Kind::Punct('(')), _)
                if matches!(id.as_str(), "include" | "include_str" | "include_bytes") =>
            {
                tokens.get(index + 3)
            }
            _ => None,
        };
        if let Some(Token {
            kind: Kind::Str(target),
            line,
        }) = included
        {
            let found = match normalize(&base.join(target)) {
                None => blocker(target, *line, false),
                Some(inside) if !listed.contains(&inside) => blocker(target, *line, true),
                Some(_) => None,
            };
            out.extend(found);
        }

        // `CARGO_MANIFEST_DIR` joined with a path that climbs out, within one statement
        match &token.kind {
            Kind::Ident(id) | Kind::Str(id) if id == "CARGO_MANIFEST_DIR" => manifest_dir = true,
            Kind::Punct(';' | '{' | '}') => manifest_dir = false,
            Kind::Str(path) if manifest_dir && climbs(path) => {
                out.extend(blocker(path, token.line, false));
            }
            _ => {}
        }

        scope.step(&tokens, index);
    }
    out
}

/// Whether a path string climbs above the directory it is joined to
fn climbs(path: &str) -> bool {
    let path = path.strip_prefix('/').unwrap_or(path);
    path == ".." || path.starts_with("../")
}

/// Where the scan is relative to items under `#[cfg(test)]`
#[derive(Debug, Default)]
enum TestScope {
    /// Production code
    #[default]
    Outside,
    /// After `#[cfg(test)]`, before its item's body or end, at brace depth `depth`
    Pending { depth: usize, at: usize },
    /// Inside the body of a test item that opened at brace depth `depth`
    Inside { depth: usize, at: usize },
    /// Production code at brace depth `at`
    Depth { at: usize },
}

impl TestScope {
    fn in_test(&self) -> bool {
        matches!(self, Self::Pending { .. } | Self::Inside { .. })
    }

    fn depth(&self) -> usize {
        match *self {
            Self::Outside => 0,
            Self::Pending { at, .. } | Self::Inside { at, .. } | Self::Depth { at } => at,
        }
    }

    /// Moves past `tokens[index]`
    fn step(&mut self, tokens: &[Token], index: usize) {
        let depth = self.depth();
        let kind = &tokens[index].kind;
        *self = match (&*self, kind) {
            (Self::Outside | Self::Depth { .. }, Kind::Punct('#'))
                if is_cfg_test(&tokens[index..]) =>
            {
                Self::Pending { depth, at: depth }
            }
            (Self::Pending { depth: item, .. }, Kind::Punct('{')) if depth == *item => {
                Self::Inside {
                    depth: *item,
                    at: depth + 1,
                }
            }
            // `mod tests;`, or a field or match arm ending at `,`
            (Self::Pending { depth: item, .. }, Kind::Punct(';' | ',')) if depth == *item => {
                Self::Depth { at: depth }
            }
            // the last field or arm, ended by its parent's closing brace
            (Self::Pending { depth: item, .. }, Kind::Punct('}')) if depth == *item => {
                Self::Depth {
                    at: depth.saturating_sub(1),
                }
            }
            (Self::Inside { depth: item, .. }, Kind::Punct('}')) if depth == item + 1 => {
                Self::Depth { at: *item }
            }
            (_, Kind::Punct('{')) => self.with_depth(depth + 1),
            (_, Kind::Punct('}')) => self.with_depth(depth.saturating_sub(1)),
            _ => return,
        };
    }

    fn with_depth(&self, at: usize) -> Self {
        match *self {
            Self::Pending { depth, .. } => Self::Pending { depth, at },
            Self::Inside { depth, .. } => Self::Inside { depth, at },
            Self::Outside | Self::Depth { .. } => Self::Depth { at },
        }
    }
}

/// Whether `tokens` start with `#[cfg(test)]`
fn is_cfg_test(tokens: &[Token]) -> bool {
    let want = [
        Kind::Punct('#'),
        Kind::Punct('['),
        Kind::Ident("cfg".to_owned()),
        Kind::Punct('('),
        Kind::Ident("test".to_owned()),
        Kind::Punct(')'),
        Kind::Punct(']'),
    ];
    tokens.len() >= want.len() && tokens.iter().zip(&want).all(|(t, w)| t.kind == *w)
}

/// A Rust token, as far as the include scan needs one
#[derive(Debug, Clone, PartialEq, Eq)]
enum Kind {
    /// An identifier or keyword
    Ident(String),
    /// A string literal's contents, plain, byte, C or raw
    Str(String),
    /// Any other single character outside literals and comments
    Punct(char),
}

#[derive(Debug)]
struct Token {
    kind: Kind,
    /// The line the token starts on, from 1
    line: usize,
}

/// Splits Rust source into identifiers, string literals and punctuation, skipping
/// comments, character literals, lifetimes and numbers
fn tokenize(text: &str) -> Vec<Token> {
    let chars: Vec<char> = text.chars().collect();
    let mut tokens = Vec::new();
    let mut i = 0;
    let mut line = 1;
    let advance = |i: &mut usize, line: &mut usize, n: usize| {
        for c in &chars[*i..(*i + n).min(chars.len())] {
            if *c == '\n' {
                *line += 1;
            }
        }
        *i = (*i + n).min(chars.len());
    };

    while i < chars.len() {
        let c = chars[i];
        let next = chars.get(i + 1).copied();
        let start = line;
        if c == '/' && next == Some('/') {
            while i < chars.len() && chars[i] != '\n' {
                i += 1;
            }
        } else if c == '/' && next == Some('*') {
            let mut nesting = 0usize;
            loop {
                match (chars.get(i), chars.get(i + 1)) {
                    (Some('/'), Some('*')) => {
                        nesting += 1;
                        advance(&mut i, &mut line, 2);
                    }
                    (Some('*'), Some('/')) => {
                        advance(&mut i, &mut line, 2);
                        nesting -= 1;
                        if nesting == 0 {
                            break;
                        }
                    }
                    (Some(_), _) => advance(&mut i, &mut line, 1),
                    (None, _) => break,
                }
            }
        } else if let Some((prefix, hashes)) = raw_string_start(&chars[i..]) {
            advance(&mut i, &mut line, prefix);
            let close: Vec<char> = std::iter::once('"')
                .chain(std::iter::repeat_n('#', hashes))
                .collect();
            let begin = i;
            while i < chars.len() && !chars[i..].starts_with(&close) {
                advance(&mut i, &mut line, 1);
            }
            let value: String = chars[begin..i].iter().collect();
            advance(&mut i, &mut line, close.len());
            tokens.push(Token {
                kind: Kind::Str(value),
                line: start,
            });
        } else if c == '"' || (matches!(c, 'b' | 'c') && next == Some('"')) {
            advance(&mut i, &mut line, if c == '"' { 1 } else { 2 });
            let mut value = String::new();
            while i < chars.len() && chars[i] != '"' {
                if chars[i] == '\\' {
                    if let Some(&escaped) = chars.get(i + 1) {
                        value.push(escaped);
                    }
                    advance(&mut i, &mut line, 2);
                } else {
                    value.push(chars[i]);
                    advance(&mut i, &mut line, 1);
                }
            }
            advance(&mut i, &mut line, 1);
            tokens.push(Token {
                kind: Kind::Str(value),
                line: start,
            });
        } else if c == '\'' || (c == 'b' && next == Some('\'')) {
            let quote = if c == '\'' { i } else { i + 1 };
            match (chars.get(quote + 1), chars.get(quote + 2)) {
                // an escaped character literal
                (Some('\\'), _) => {
                    i = quote + 3;
                    while i < chars.len() && chars[i] != '\'' {
                        i += 1;
                    }
                    i += 1;
                }
                // a one-character literal
                (Some(_), Some('\'')) => i = quote + 3,
                // a lifetime or label: skip the quote, the name follows as an identifier
                _ => i = quote + 1,
            }
        } else if c.is_alphabetic() || c == '_' {
            let begin = i;
            while i < chars.len() && (chars[i].is_alphanumeric() || chars[i] == '_') {
                i += 1;
            }
            let ident: String = chars[begin..i].iter().collect();
            tokens.push(Token {
                kind: Kind::Ident(ident),
                line: start,
            });
        } else if c.is_ascii_digit() {
            while i < chars.len() && (chars[i].is_alphanumeric() || chars[i] == '_') {
                i += 1;
            }
        } else if c.is_whitespace() {
            advance(&mut i, &mut line, 1);
        } else {
            tokens.push(Token {
                kind: Kind::Punct(c),
                line: start,
            });
            i += 1;
        }
    }
    tokens
}

/// The prefix length and hash count when `chars` start a raw string: `r"`, `r#"`, `br##"`
/// and so on, also `cr`
fn raw_string_start(chars: &[char]) -> Option<(usize, usize)> {
    let after_prefix = match chars {
        ['r', ..] => 1,
        ['b' | 'c', 'r', ..] => 2,
        _ => return None,
    };
    let hashes = chars[after_prefix..]
        .iter()
        .take_while(|&&c| c == '#')
        .count();
    (chars.get(after_prefix + hashes) == Some(&'"')).then_some((after_prefix + hashes + 1, hashes))
}

/// Whether `file` holds only test, example or bench code: a target under tests/, examples/
/// or benches/, or a module file named `tests` or under a `tests` directory
fn is_test_file(file: &Path) -> bool {
    let dirs = file.parent().into_iter().flat_map(Path::components);
    dirs.into_iter().any(|c| {
        matches!(c, Component::Normal(part) if part == "tests" || part == "examples" || part == "benches")
    }) || file.file_stem().is_some_and(|stem| stem == "tests")
}

/// `path` with `.` and `..` resolved, or `None` when it climbs above its start
fn normalize(path: &Path) -> Option<PathBuf> {
    let mut out = PathBuf::new();
    for component in path.components() {
        match component {
            Component::CurDir => {}
            Component::ParentDir => {
                if !out.pop() {
                    return None;
                }
            }
            Component::Normal(part) => out.push(part),
            Component::RootDir | Component::Prefix(_) => return None,
        }
    }
    Some(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn flags_includes_outside_the_crate_or_left_out() {
        let listed: BTreeSet<PathBuf> = ["src/lib.rs", "src/kept.rs", "cu/prelude.cuh"]
            .into_iter()
            .map(PathBuf::from)
            .collect();
        let text = r#"
#[path = "../../model/cset.rs"]
mod cset;
#[path = "kept.rs"]
mod kept;
pub const P: &str = include_str!("../cu/prelude.cuh");
pub const Q: &str = include_str!("../cu/missing.cuh");
let d = concat!(env!("CARGO_MANIFEST_DIR"), "/../specs/regress");

#[cfg(test)]
mod tests {
    const F: &str = include_str!("../../model/gen/trace_pruned.rs");
}
"#;
        let found = include_blockers(Path::new("src/lib.rs"), text, &listed);
        assert_eq!(
            found,
            vec![
                Blocker::OutsideCrate {
                    file: PathBuf::from("src/lib.rs"),
                    line: 2,
                    target: "../../model/cset.rs".to_owned(),
                },
                Blocker::NotPackaged {
                    file: PathBuf::from("src/lib.rs"),
                    line: 7,
                    target: "../cu/missing.cuh".to_owned(),
                },
                Blocker::OutsideCrate {
                    file: PathBuf::from("src/lib.rs"),
                    line: 8,
                    target: "/../specs/regress".to_owned(),
                },
                Blocker::TestOnly {
                    file: PathBuf::from("src/lib.rs"),
                    line: 12,
                    target: "../../model/gen/trace_pruned.rs".to_owned(),
                },
            ]
        );
        let in_tests_dir = include_blockers(
            Path::new("tests/live.rs"),
            r#"#[path = "../../model/gen/live_weak.rs"]"#,
            &listed,
        );
        assert_eq!(
            in_tests_dir,
            vec![Blocker::TestOnly {
                file: PathBuf::from("tests/live.rs"),
                line: 1,
                target: "../../model/gen/live_weak.rs".to_owned(),
            }]
        );
    }

    #[test]
    fn production_code_after_a_test_module_is_checked() {
        let listed: BTreeSet<PathBuf> = [PathBuf::from("src/lib.rs")].into();
        let text = r#"
#[cfg(test)]
mod tests {
    #[test]
    fn probe_has_contents() {
        assert!(!super::PROBE.is_empty());
    }
}

pub const PROBE: &str = include_str!("../../../probe-external.txt");
"#;
        assert_eq!(
            include_blockers(Path::new("src/lib.rs"), text, &listed),
            vec![Blocker::OutsideCrate {
                file: PathBuf::from("src/lib.rs"),
                line: 10,
                target: "../../../probe-external.txt".to_owned(),
            }]
        );
    }

    #[test]
    fn raw_strings_and_comments_are_read_as_rust() {
        let listed: BTreeSet<PathBuf> = [PathBuf::from("src/lib.rs")].into();
        let text = r###"
// include_str!("../commented.txt")
/* #[path = "../../commented.rs"] /* nested */ */
const QUOTE: char = '"';
pub const A: &str = include_str!(r"../../../probe-external.txt");
pub const B: &[u8] = include_bytes!(br#"../../"quoted".bin"#);
#[path = r##"../../model/cset.rs"##]
mod cset;
"###;
        let outside = |line, target: &str| Blocker::OutsideCrate {
            file: PathBuf::from("src/lib.rs"),
            line,
            target: target.to_owned(),
        };
        assert_eq!(
            include_blockers(Path::new("src/lib.rs"), text, &listed),
            vec![
                outside(5, "../../../probe-external.txt"),
                outside(6, r#"../../"quoted".bin"#),
                outside(7, "../../model/cset.rs"),
            ]
        );
    }

    #[test]
    fn path_only_dev_dependencies_are_allowed() {
        let dependencies: Vec<Dependency> = serde_json::from_str(
            r#"[
                {"name": "warpspec-syntax", "req": "*", "path": "/w/syntax", "kind": "dev"},
                {"name": "warpspec-lir", "req": "*", "path": "/w/lir", "kind": null},
                {"name": "warpspec-ptx", "req": "*", "path": "/w/ptx", "kind": "build"},
                {"name": "warpspec-trace", "req": "=0.2.1", "path": "/w/trace", "kind": null},
                {"name": "serde", "req": "*", "path": null, "kind": null}
            ]"#,
        )
        .expect("metadata dependencies");
        assert_eq!(
            unversioned(&dependencies),
            vec![
                Blocker::Unversioned {
                    dependency: "warpspec-lir".to_owned(),
                },
                Blocker::Unversioned {
                    dependency: "warpspec-ptx".to_owned(),
                },
            ]
        );
    }

    #[test]
    fn size_is_the_compressed_tarball() {
        let dir = tempfile::tempdir().expect("temp dir");
        let listed: BTreeSet<PathBuf> = ["padding.txt", "noise.bin"]
            .into_iter()
            .map(PathBuf::from)
            .collect();

        // 11 MiB of zeros packs far below the limit
        std::fs::write(dir.path().join("padding.txt"), vec![0u8; 11 << 20]).expect("write");
        let compressible =
            packed_size(dir.path(), Path::new("/nonexistent"), &listed).expect("packed size");
        assert!(compressible > 0 && compressible < 1 << 20, "{compressible}");

        // 11 MiB that gzip cannot shrink packs above it
        let mut state = 0x9e37_79b9_7f4a_7c15u64;
        let noise: Vec<u8> = (0..11 << 20)
            .map(|_| {
                state ^= state << 13;
                state ^= state >> 7;
                state ^= state << 17;
                state as u8
            })
            .collect();
        std::fs::write(dir.path().join("noise.bin"), noise).expect("write");
        let incompressible =
            packed_size(dir.path(), Path::new("/nonexistent"), &listed).expect("packed size");
        assert!(incompressible > CRATES_IO_LIMIT, "{incompressible}");
    }
}
