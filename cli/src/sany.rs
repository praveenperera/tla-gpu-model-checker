//! `warpspec sany`: SANY's parser and semantic checker, for the scripts, editors and agents
//! written for `java tla2sany.SANY`, run in-process by the Rust front end (`warpspec-syntax`)
//! with no Java
//!
//! Modules named by EXTENDS and INSTANCE resolve as `warpspec check` resolves them: the spec's
//! directory, then each `--lib` directory, then each `TLA_PATH` directory, then the built-in
//! CommunityModules, TLC and TLAPS modules, then the standard modules. Each error is printed
//! on stderr as `FILE:LINE:COL: ...`, and the exit code is SANY's with `-error-codes`: 0 when
//! every spec is accepted, 4 for a semantic or level error, and 255 for a spec that is missing
//! or does not parse. SANY without `-error-codes` exits 0 on a semantic error; warpspec never
//! does, so a rejected spec cannot pass for an accepted one

use std::ffi::OsString;
use std::fmt;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use serde_json::{Value, json};
use warpspec_syntax::{Checked, Diagnostic, Phase, check_file};

/// The colon- (`;` on Windows) separated directories searched after `--lib`
pub const TLA_PATH: &str = "TLA_PATH";

const USAGE: &str = "Usage: warpspec sany [--lib DIR]... [--json] SPEC[.tla]...";

const HELP: &str = "\
warpspec sany: parse and check TLA+ modules as SANY does, with no Java

Usage: warpspec sany [--lib DIR]... [--json] SPEC[.tla]...

Checks each SPEC and every module it extends or instantiates: syntax, name resolution,
arities and levels. Prints nothing when every spec is accepted, and each error on stderr as
FILE:LINE:COL otherwise. Exits with SANY's codes: 0 accepted, 4 a semantic or level error,
255 a spec that is missing or does not parse, and 1 for a bad command line.

Modules resolve from the spec's directory, then each --lib DIR, then each TLA_PATH directory,
then the built-in CommunityModules, TLC and TLAPS modules, then the standard modules.

Options:
  --lib DIR           another directory to look for modules in (repeatable)
  --json              print one JSON object on stdout instead of errors on stderr
  -error-codes        accepted: warpspec always exits non-zero on an error
  -h, -help, --help   print this help";

/// SANY switches warpspec has no counterpart for, refused because ignoring them would lose
/// what they ask for, with why
const UNSUPPORTED: &[(&str, &str)] = &[
    ("-S", "warpspec sany always runs the semantic checks"),
    ("-s", "warpspec sany always runs the semantic checks"),
    ("-L", "warpspec sany always runs the level checks"),
    ("-l", "warpspec sany always runs the level checks"),
    ("-D", "warpspec sany has no SANY debugging output"),
    ("-d", "warpspec sany has no SANY debugging output"),
    ("-STAT", "warpspec sany prints no SANY statistics"),
    ("-stat", "warpspec sany prints no SANY statistics"),
];

/// A `warpspec sany` command line, parsed
#[derive(Debug, PartialEq)]
pub struct Invocation {
    /// The root modules to check, each with its `.tla` extension
    pub specs: Vec<PathBuf>,
    /// The `--lib` directories, in order
    pub libs: Vec<PathBuf>,
    pub json: bool,
}

/// Why a command line cannot run
#[derive(Debug, PartialEq)]
pub enum ArgError {
    /// `-h`, `-help` or `--help`: print the options
    Help,
    Unknown(String),
    Unsupported {
        flag: String,
        why: &'static str,
    },
    MissingValue(String),
    NoSpec,
}

impl fmt::Display for ArgError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Help => f.write_str("--help"),
            Self::Unknown(flag) => write!(f, "unrecognized option: {flag}"),
            Self::Unsupported { flag, why } => {
                write!(f, "the SANY option {flag} is not supported: {why}")
            }
            Self::MissingValue(flag) => write!(f, "the option {flag} needs a value"),
            Self::NoSpec => f.write_str("missing input TLA+ module"),
        }
    }
}

/// The specs and options of `warpspec sany`, as `java tla2sany.SANY` takes them plus `--lib`
/// and `--json`
pub fn parse(args: &[OsString]) -> Result<Invocation, ArgError> {
    let mut inv = Invocation {
        specs: Vec::new(),
        libs: Vec::new(),
        json: false,
    };
    let mut args = args.iter();
    let mut only_specs = false;
    while let Some(arg) = args.next() {
        let text = arg.to_string_lossy();
        if only_specs || !text.starts_with('-') || text == "-" {
            inv.specs.push(with_extension(PathBuf::from(arg)));
            continue;
        }
        match &*text {
            "--" => only_specs = true,
            "-h" | "-help" | "--help" => return Err(ArgError::Help),
            "-error-codes" | "--error-codes" => {}
            "--json" => inv.json = true,
            "--lib" => {
                let dir = args
                    .next()
                    .ok_or_else(|| ArgError::MissingValue("--lib".into()))?;
                inv.libs.push(PathBuf::from(dir));
            }
            flag => match flag.strip_prefix("--lib=") {
                Some(dir) => inv.libs.push(PathBuf::from(dir)),
                None => {
                    return Err(match UNSUPPORTED.iter().find(|(name, _)| *name == flag) {
                        Some(&(name, why)) => ArgError::Unsupported {
                            flag: name.into(),
                            why,
                        },
                        None => ArgError::Unknown(flag.into()),
                    });
                }
            },
        }
    }
    if inv.specs.is_empty() {
        return Err(ArgError::NoSpec);
    }
    Ok(inv)
}

/// SANY reads `Spec` as `Spec.tla`
fn with_extension(spec: PathBuf) -> PathBuf {
    if spec.extension().is_some_and(|e| e == "tla") {
        return spec;
    }
    let mut name = spec.into_os_string();
    name.push(".tla");
    PathBuf::from(name)
}

/// How a spec fared, ordered by how badly, so a run's exit code is its worst spec's
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Outcome {
    Accepted,
    /// A semantic or level error: SANY's exit 4 under `-error-codes`
    SemanticError,
    /// A spec or module that is missing or does not parse: SANY's exit 255 (its -1)
    ParseError,
}

impl Outcome {
    fn of(checked: &Checked) -> Self {
        let parse = |d: &Diagnostic| matches!(d.phase, Phase::Load | Phase::Parse);
        match checked.errors() {
            [] => Self::Accepted,
            errors if errors.iter().any(parse) => Self::ParseError,
            _ => Self::SemanticError,
        }
    }

    pub fn exit_code(self) -> u8 {
        match self {
            Self::Accepted => 0,
            Self::SemanticError => 4,
            Self::ParseError => 255,
        }
    }
}

/// One spec, checked
pub struct SpecResult {
    pub spec: PathBuf,
    pub checked: Checked,
}

impl SpecResult {
    pub fn outcome(&self) -> Outcome {
        Outcome::of(&self.checked)
    }
}

/// Checks each spec of `inv` with `extra_libs` searched after its `--lib` directories
pub fn run(inv: &Invocation, extra_libs: &[PathBuf]) -> Vec<SpecResult> {
    let library = warpspec_modules::library(inv.libs.iter().chain(extra_libs).cloned().collect());
    inv.specs
        .iter()
        .map(|spec| SpecResult {
            spec: spec.clone(),
            checked: check_file(spec, &library),
        })
        .collect()
}

/// The directories `TLA_PATH` names, in order
pub fn tla_path() -> Vec<PathBuf> {
    std::env::var_os(TLA_PATH)
        .map(|v| {
            std::env::split_paths(&v)
                .filter(|d| !d.as_os_str().is_empty())
                .collect()
        })
        .unwrap_or_default()
}

/// `warpspec sany`: checks the specs the command line `args` names, with `libs` searched
/// first, as `-DTLA-Library` names them to `warpspec java`
pub fn main(args: &[OsString], libs: &[PathBuf]) -> ExitCode {
    let mut inv = match parse(args) {
        Ok(inv) => inv,
        Err(ArgError::Help) => {
            println!("{HELP}");
            return ExitCode::SUCCESS;
        }
        Err(e) => {
            if args.iter().any(|a| a == "--json") {
                println!(
                    "{}",
                    json!({ "accepted": false, "exit_code": 1, "error": e.to_string(), "specs": [] })
                );
            } else {
                eprintln!("warpspec sany: {e}\n{USAGE}");
            }
            return ExitCode::from(1);
        }
    };
    inv.libs.splice(0..0, libs.iter().cloned());
    let results = run(&inv, &tla_path());
    let worst = results
        .iter()
        .map(SpecResult::outcome)
        .max()
        .unwrap_or(Outcome::Accepted);
    if inv.json {
        println!("{}", to_json(&results, worst));
    } else {
        for r in &results {
            for d in r.checked.errors() {
                eprintln!("{}", Shown::new(d, &r.spec, "error"));
            }
            for d in r.checked.warnings() {
                eprintln!("{}", Shown::new(d, &r.spec, "warning"));
            }
        }
    }
    ExitCode::from(worst.exit_code())
}

/// A diagnostic as `warpspec sany` prints it: `FILE:LINE:COL: PHASE error in module M: ...`
struct Shown<'a> {
    d: &'a Diagnostic,
    file: Option<&'a Path>,
    severity: &'static str,
}

impl<'a> Shown<'a> {
    fn new(d: &'a Diagnostic, spec: &'a Path, severity: &'static str) -> Self {
        Self {
            d,
            file: file_of(d, spec),
            severity,
        }
    }
}

impl fmt::Display for Shown<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let d = self.d;
        match (self.file, &d.range) {
            (Some(file), Some(r)) => {
                write!(f, "{}:{}:{}: ", file.display(), r.begin_line, r.begin_col)?
            }
            (Some(file), None) => write!(f, "{}: ", file.display())?,
            // a standard or built-in module, or SANY's built-ins, have no file
            (None, Some(r)) => write!(f, "{}:{}:{}: ", d.module, r.begin_line, r.begin_col)?,
            (None, None) => {}
        }
        write!(
            f,
            "{} {} in module {}: {}",
            d.phase, self.severity, d.module, d.message
        )
    }
}

/// The file `d` is in: the one the front end read its module from, or else the spec itself
/// when the error is in the spec's own module, as when the spec is missing
fn file_of<'a>(d: &'a Diagnostic, spec: &'a Path) -> Option<&'a Path> {
    d.file.as_deref().or_else(|| {
        spec.file_stem()
            .is_some_and(|stem| *stem == *d.module)
            .then_some(spec)
    })
}

fn diagnostic_json(d: &Diagnostic, spec: &Path) -> Value {
    json!({
        "phase": d.phase.to_string(),
        "module": d.module,
        "file": file_of(d, spec),
        "range": d.range.map(|r| json!({
            "begin_line": r.begin_line,
            "begin_col": r.begin_col,
            "end_line": r.end_line,
            "end_col": r.end_col,
        })),
        "message": d.message,
    })
}

/// The JSON report: whether every spec was accepted, the exit code, and each spec's errors
/// and warnings
fn to_json(results: &[SpecResult], worst: Outcome) -> Value {
    let specs: Vec<Value> = results
        .iter()
        .map(|r| {
            let diags = |list: &[Diagnostic]| -> Vec<Value> {
                list.iter().map(|d| diagnostic_json(d, &r.spec)).collect()
            };
            json!({
                "spec": r.spec,
                "module": r.checked.root(),
                "accepted": r.checked.accepted(),
                "errors": diags(r.checked.errors()),
                "warnings": diags(r.checked.warnings()),
            })
        })
        .collect();
    json!({
        "accepted": worst == Outcome::Accepted,
        "exit_code": worst.exit_code(),
        "specs": specs,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn args(a: &[&str]) -> Vec<OsString> {
        a.iter().map(OsString::from).collect()
    }

    #[test]
    fn parses_sany_and_warpspec_options() {
        let inv = parse(&args(&[
            "-error-codes",
            "--lib",
            "a",
            "--lib=b",
            "--json",
            "Spec",
            "dir/Other.tla",
        ]))
        .expect("the arguments parse");
        assert_eq!(
            inv,
            Invocation {
                specs: vec!["Spec.tla".into(), "dir/Other.tla".into()],
                libs: vec!["a".into(), "b".into()],
                json: true,
            }
        );
        assert_eq!(
            parse(&args(&["--", "-odd"])).expect("parses").specs,
            vec![PathBuf::from("-odd.tla")]
        );
        assert_eq!(parse(&args(&["-error-codes"])), Err(ArgError::NoSpec));
        assert_eq!(
            parse(&args(&["--lib"])),
            Err(ArgError::MissingValue("--lib".into()))
        );
        assert_eq!(
            parse(&args(&["-x", "S"])),
            Err(ArgError::Unknown("-x".into()))
        );
        assert!(matches!(
            parse(&args(&["-S", "S"])),
            Err(ArgError::Unsupported { flag, .. }) if flag == "-S"
        ));
    }

    #[test]
    fn the_worst_spec_sets_the_exit_code() {
        assert!(Outcome::ParseError > Outcome::SemanticError);
        assert!(Outcome::SemanticError > Outcome::Accepted);
        assert_eq!(
            [Outcome::Accepted, Outcome::SemanticError]
                .into_iter()
                .max()
                .map(Outcome::exit_code),
            Some(4)
        );
    }
}
