//! `warpspec java`: a stand-in for `java` under the scripts, editors and agents that run the
//! TLA+ tools as `java -XX:+UseParallelGC -cp tla2tools.jar tlc2.TLC ...` or
//! `java ... tla2sany.SANY ...`. It skips the JVM's own options, keeps `-DTLA-Library` as the
//! module search path, and runs the main class's warpspec counterpart: `tlc2.TLC` as
//! `warpspec tlc` and `tla2sany.SANY` as `warpspec sany`. Any other main class is refused with
//! an error, so a script never takes a tool that did not run for one that passed

use std::ffi::OsString;
use std::fmt;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use crate::{sany, tlc};

/// The Java system property SANY and TLC read their module search path from
const TLA_LIBRARY: &str = "-DTLA-Library=";

const USAGE: &str = "Usage: warpspec java [JVM_OPTIONS] MAIN_CLASS [ARGS]...";

const HELP: &str = "\
warpspec java: run the TLA+ tools' Java command lines with warpspec

Usage: warpspec java [JVM_OPTIONS] MAIN_CLASS [ARGS]...

Takes the command line a script or editor gives `java` and runs the main class's warpspec
counterpart, with the same arguments and exit codes:

  tlc2.TLC        warpspec tlc   (also `-jar tla2tools.jar`, whose main class it is)
  tla2sany.SANY   warpspec sany

JVM options (-cp and -classpath with their path, -X..., -XX:..., -D..., -ea, -server, ...) are
skipped, except -DTLA-Library=DIRS, whose directories are searched for modules as --lib
directories are. Any other main class, such as pcal.trans, exits 1 with an error.";

/// The main classes warpspec runs
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Tool {
    /// `tlc2.TLC`, run as `warpspec tlc`
    Tlc,
    /// `tla2sany.SANY`, run as `warpspec sany`
    Sany,
}

impl Tool {
    fn of(class: &str) -> Option<Self> {
        match class {
            "tlc2.TLC" => Some(Self::Tlc),
            "tla2sany.SANY" => Some(Self::Sany),
            _ => None,
        }
    }
}

/// A `java` command line, parsed
#[derive(Debug, PartialEq)]
pub struct Invocation {
    pub tool: Tool,
    /// The directories `-DTLA-Library` names, in order
    pub libs: Vec<PathBuf>,
    /// The arguments after the main class, the tool's own
    pub args: Vec<OsString>,
}

/// What a `java` command line asks for, when it is not a tool to run
#[derive(Debug, PartialEq)]
pub enum ArgError {
    /// `-help`, `-h`, `-?` or `--help`
    Help,
    /// `-version` or `--version`
    Version,
    /// A JVM option this shim does not know, which a real `java` might read otherwise
    Unknown(String),
    MissingValue(String),
    NoMainClass,
    /// `-jar` with a jar other than tla2tools.jar, whose main class is unknown
    UnknownJar(String),
    /// A main class warpspec has no counterpart for
    UnsupportedClass(String),
}

impl fmt::Display for ArgError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Help => f.write_str("-help"),
            Self::Version => f.write_str("-version"),
            Self::Unknown(flag) => write!(f, "unrecognized java option: {flag}"),
            Self::MissingValue(flag) => write!(f, "the java option {flag} needs a value"),
            Self::NoMainClass => f.write_str("missing the main class, such as tlc2.TLC"),
            Self::UnknownJar(jar) => write!(
                f,
                "cannot tell the main class of {jar}: warpspec java runs -jar only for tla2tools.jar (tlc2.TLC); name the main class instead"
            ),
            Self::UnsupportedClass(class) if class == "pcal.trans" => f.write_str(
                "pcal.trans, the PlusCal translator, has no warpspec counterpart yet; run it with Java and the TLA+ tools, then check the translated spec with warpspec",
            ),
            Self::UnsupportedClass(class) => write!(
                f,
                "warpspec java runs only tlc2.TLC (warpspec tlc) and tla2sany.SANY (warpspec sany), not {class}; run {class} with Java and the TLA+ tools"
            ),
        }
    }
}

/// JVM options whose value is the next argument
const WITH_VALUE: &[&str] = &[
    "-cp",
    "-classpath",
    "--class-path",
    "-p",
    "--module-path",
    "--upgrade-module-path",
    "--add-modules",
    "--add-opens",
    "--add-exports",
    "--add-reads",
    "--limit-modules",
    "--patch-module",
    "--enable-native-access",
];

/// JVM options that tune the JVM alone, by prefix
const SKIPPED_PREFIXES: &[&str] = &[
    "-X",
    "-D",
    "-ea",
    "-da",
    "-enableassertions",
    "-disableassertions",
    "-esa",
    "-dsa",
    "-enablesystemassertions",
    "-disablesystemassertions",
    "-verbose",
    "-javaagent:",
    "-agentlib:",
    "-agentpath:",
    "-splash:",
];

/// JVM options that tune the JVM alone, whole
const SKIPPED: &[&str] = &["-server", "-client", "-showversion", "--enable-preview"];

/// The tool and its arguments a `java` command line runs
pub fn parse(args: &[OsString]) -> Result<Invocation, ArgError> {
    let mut libs = Vec::new();
    let mut args = args.iter();
    while let Some(arg) = args.next() {
        let text = arg.to_string_lossy();
        let class = match &*text {
            "-help" | "-h" | "-?" | "--help" => return Err(ArgError::Help),
            "-version" | "--version" | "-fullversion" => return Err(ArgError::Version),
            "-jar" => {
                let jar = args
                    .next()
                    .ok_or_else(|| ArgError::MissingValue("-jar".into()))?;
                let jar = Path::new(jar);
                let is_tla2tools = jar
                    .file_name()
                    .is_some_and(|n| n.to_string_lossy().starts_with("tla2tools"));
                if !is_tla2tools {
                    return Err(ArgError::UnknownJar(jar.display().to_string()));
                }
                // tla2tools.jar's manifest names tlc2.TLC
                "tlc2.TLC"
            }
            flag if WITH_VALUE.contains(&flag) => {
                args.next()
                    .ok_or_else(|| ArgError::MissingValue(flag.into()))?;
                continue;
            }
            flag if flag.starts_with(TLA_LIBRARY) => {
                let dirs = &flag[TLA_LIBRARY.len()..];
                libs.extend(std::env::split_paths(dirs).filter(|d| !d.as_os_str().is_empty()));
                continue;
            }
            flag if SKIPPED.contains(&flag)
                || SKIPPED_PREFIXES.iter().any(|p| flag.starts_with(p))
                // `--add-opens=a/b=c` and the like
                || (flag.starts_with("--") && flag.contains('=')) =>
            {
                continue;
            }
            flag if flag.starts_with('-') => return Err(ArgError::Unknown(flag.into())),
            class => class,
        };
        let tool = Tool::of(class).ok_or_else(|| ArgError::UnsupportedClass(class.into()))?;
        return Ok(Invocation {
            tool,
            libs,
            args: args.cloned().collect(),
        });
    }
    Err(ArgError::NoMainClass)
}

/// `warpspec java`: runs the tool the `java` command line `args` names, exiting with its exit
/// code, or 1 when there is none to run
pub fn main(args: &[OsString]) -> ExitCode {
    match parse(args) {
        Ok(Invocation {
            tool: Tool::Tlc,
            libs,
            args,
        }) => tlc::main(&args, &libs),
        Ok(Invocation {
            tool: Tool::Sany,
            libs,
            args,
        }) => sany::main(&args, &libs),
        Err(ArgError::Help) => {
            println!("{HELP}");
            ExitCode::SUCCESS
        }
        // java prints its version on stderr, where a script that probes it looks
        Err(ArgError::Version) => {
            eprintln!(
                "warpspec {}: runs tlc2.TLC and tla2sany.SANY without Java",
                env!("CARGO_PKG_VERSION")
            );
            ExitCode::SUCCESS
        }
        Err(e) => {
            eprintln!("warpspec java: {e}\n{USAGE}");
            ExitCode::from(1)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn args(a: &[&str]) -> Vec<OsString> {
        a.iter().map(OsString::from).collect()
    }

    #[test]
    fn skips_jvm_options_and_keeps_the_library() {
        let lib = std::env::join_paths(["a", "b"]).expect("joins");
        let lib = format!("{TLA_LIBRARY}{}", lib.to_string_lossy());
        let inv = parse(&args(&[
            "-XX:+UseParallelGC",
            "-Xmx4g",
            "-cp",
            "/x/tla2tools.jar",
            "-Dtlc2.TLC.stopAfter=10",
            &lib,
            "-ea",
            "-server",
            "--add-opens=java.base/java.lang=ALL-UNNAMED",
            "tlc2.TLC",
            "-workers",
            "4",
            "-cp",
            "Spec",
        ]))
        .expect("the arguments parse");
        assert_eq!(
            inv,
            Invocation {
                tool: Tool::Tlc,
                libs: vec!["a".into(), "b".into()],
                // the tool's own arguments are passed on whole, JVM-like or not
                args: args(&["-workers", "4", "-cp", "Spec"]),
            }
        );
        let inv = parse(&args(&["-classpath", "t.jar", "tla2sany.SANY", "S.tla"]))
            .expect("the arguments parse");
        assert_eq!((inv.tool, inv.args), (Tool::Sany, args(&["S.tla"])));
        let inv = parse(&args(&["-jar", "/opt/tla2tools.jar", "S"])).expect("parses");
        assert_eq!(inv.tool, Tool::Tlc);
    }

    #[test]
    fn refuses_what_it_cannot_run() {
        assert_eq!(parse(&args(&["-cp", "t.jar"])), Err(ArgError::NoMainClass));
        assert_eq!(
            parse(&args(&["-cp"])),
            Err(ArgError::MissingValue("-cp".into()))
        );
        assert_eq!(
            parse(&args(&["-cp", "t.jar", "tlc2.REPL"])),
            Err(ArgError::UnsupportedClass("tlc2.REPL".into()))
        );
        assert!(
            ArgError::UnsupportedClass("pcal.trans".into())
                .to_string()
                .contains("PlusCal")
        );
        assert_eq!(
            parse(&args(&["-jar", "other.jar"])),
            Err(ArgError::UnknownJar("other.jar".into()))
        );
        assert_eq!(
            parse(&args(&["-bogus", "tlc2.TLC"])),
            Err(ArgError::Unknown("-bogus".into()))
        );
        assert_eq!(parse(&args(&["-version"])), Err(ArgError::Version));
    }
}
