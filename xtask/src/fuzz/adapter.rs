//! The generic-checker shim FuzzTLA runs in place of a TLC-compatible tool: it checks the
//! generated module with `warpspec check` on the CPU and turns warpspec's JSON report into
//! TLC's exit status and statistics line, which FuzzTLA classifies (its ADR 0033)
//!
//! FuzzTLA files every exit status outside TLC's table as a crash and compares no crash, so
//! a refusal, an encoding stop, a warpspec fault and a timeout leave the entry out of
//! FuzzTLA's comparison. The first line of the output names which one it was, and
//! `fuzz report` reads it back
//!
//! FuzzTLA keeps no copy of the cfg it wrote, so with `--archive` the adapter keeps the module
//! and the cfg warpspec checked, under the module's digest and then the cfg's, with the
//! verdict FuzzTLA records for the check, for `fuzz extract`

use std::ffi::OsStr;
use std::fmt;
use std::fs;
use std::path::{Component, Path, PathBuf};
use std::process::Command;
use std::time::Duration;

use color_eyre::eyre::{Context, Result, eyre};
use serde::Deserialize;
use sha2::{Digest, Sha256};

use super::corpus::Verdict;
use crate::util::{self, Waited};

/// The prefix of the adapter's first output line, which `fuzz report` parses
pub const TAG: &str = "warpspec-fuzz:";

/// Exit status for a refusal, outside TLC's table so FuzzTLA files it as a crash
pub const EXIT_REFUSED: u8 = 1;
/// Exit status for a warpspec fault: a failed build, an unexpected runner failure or
/// unreadable output
pub const EXIT_FAULT: u8 = 3;
/// Exit status when warpspec ran past the adapter's limit
pub const EXIT_TIMEOUT: u8 = 4;
/// Exit status for an encoding stop, outside TLC's table so it is never compared as a failure
pub const EXIT_ENCODING: u8 = 5;

/// How one warpspec check ended, in the terms FuzzTLA compares
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Outcome {
    /// The search completed with no violation
    Passed { generated: u64, distinct: u64 },
    /// A violation TLC reports with a counterexample: an assumption (10), a deadlock (11), a
    /// safety (12) or a liveness (13) violation
    Counterexample { exit: TlcViolation, what: String },
    /// An error TLC reports as a failed evaluation (75 to 77): an invariant whose evaluation
    /// failed
    EvalError { exit: u8, message: String },
    /// warpspec's `encoding_overflow`: a successor value outside the state encoding, or an
    /// action whose evaluation failed, which warpspec does not tell apart. Also a generation
    /// stop on an initial value outside the encoding, the same stop in the first state. It
    /// is no verdict TLC could match, so it stays out of FuzzTLA's comparison
    EncodingStop { message: String },
    /// warpspec declined the spec: a construct it does not support, or a full table
    Refused { reason: Refusal, message: String },
    /// warpspec failed in a way that is a bug in warpspec itself
    Fault { kind: String, message: String },
    /// The check ran past the adapter's limit
    Timeout { seconds: u64 },
}

/// TLC's exit statuses for a counterexample
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TlcViolation {
    Assumption = 10,
    Deadlock = 11,
    Safety = 12,
    Liveness = 13,
}

/// Why warpspec declined a spec
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refusal {
    /// The generator rejected a construct
    Unsupported,
    /// The fingerprint table or frontier filled up
    Capacity,
}

impl Refusal {
    pub fn label(self) -> &'static str {
        match self {
            Self::Unsupported => "unsupported",
            Self::Capacity => "capacity",
        }
    }

    pub fn parse(label: &str) -> Option<Self> {
        [Self::Unsupported, Self::Capacity]
            .into_iter()
            .find(|r| r.label() == label)
    }
}

impl Outcome {
    /// The verdict FuzzTLA records for this outcome's exit status: anything outside TLC's
    /// table is a crash
    pub fn verdict(&self) -> Verdict {
        match self {
            Self::Passed { .. } => Verdict::Pass,
            Self::Counterexample { .. } => Verdict::Counterexample,
            Self::EvalError { .. } => Verdict::Fail,
            _ => Verdict::Crashed,
        }
    }

    /// The exit status FuzzTLA classifies, TLC's for every verdict TLC can give
    pub fn exit_code(&self) -> u8 {
        match self {
            Self::Passed { .. } => 0,
            Self::Counterexample { exit, .. } => *exit as u8,
            Self::EvalError { exit, .. } => *exit,
            Self::EncodingStop { .. } => EXIT_ENCODING,
            Self::Refused { .. } => EXIT_REFUSED,
            Self::Fault { .. } => EXIT_FAULT,
            Self::Timeout { .. } => EXIT_TIMEOUT,
        }
    }

    /// The adapter's output: the tag line, then, for a pass, TLC's statistics line, which
    /// FuzzTLA reads into the entry's distinct-state count
    pub fn render(&self) -> String {
        let mut out = format!("{TAG} {self}\n");
        if let Self::Passed {
            generated,
            distinct,
        } = self
        {
            out.push_str(&format!(
                "{generated} states generated, {distinct} distinct states found, 0 states left on queue.\n"
            ));
        }
        out
    }

    /// Parses warpspec's `--json` report, given the status its process exited with (`None`
    /// for a signal). warpspec exits with the code its report names, so a report from a
    /// process that died or exited otherwise is not trusted
    pub fn from_report(json: &str, status: Option<i32>) -> Self {
        let report: Report = match serde_json::from_str(json.trim()) {
            Ok(r) => r,
            Err(e) => {
                return Self::Fault {
                    kind: "output".into(),
                    message: format!("warpspec's output is not its JSON report: {e}"),
                };
            }
        };
        if status != Some(i32::from(report.exit_code)) {
            return Self::Fault {
                kind: "process".into(),
                message: format!(
                    "warpspec's report says exit code {}, but it exited otherwise",
                    report.exit_code
                ),
            };
        }
        let error = report.error.unwrap_or_default();
        let message = || one_line(error.message.as_deref().unwrap_or(""));
        match report.result.as_str() {
            "ok" => match report.stats {
                Some(s) => Self::Passed {
                    generated: s.generated,
                    distinct: s.distinct,
                },
                None => Self::Fault {
                    kind: "output".into(),
                    message: "a pass without statistics".into(),
                },
            },
            "violation" => {
                let v = report.violation.unwrap_or_default();
                let exit = if v.kind.as_deref() == Some("temporal") {
                    TlcViolation::Liveness
                } else {
                    TlcViolation::Safety
                };
                Self::Counterexample {
                    exit,
                    what: v.property.unwrap_or_default(),
                }
            }
            "deadlock" => Self::Counterexample {
                exit: TlcViolation::Deadlock,
                what: "deadlock".into(),
            },
            "error" => match error.kind.as_str() {
                "assumption" => Self::Counterexample {
                    exit: TlcViolation::Assumption,
                    what: message(),
                },
                "encoding_overflow" => Self::EncodingStop { message: message() },
                _ => Self::EvalError {
                    exit: report.exit_code,
                    message: message(),
                },
            },
            "stopped" => match error.kind.as_str() {
                // warpspec files every failed generator run as a generation stop, so a
                // generator that panicked or died with nothing on stderr is a fault rather
                // than a construct it declined
                "generation" if generator_crashed(&message()) => Self::Fault {
                    kind: "generator".into(),
                    message: message(),
                },
                "generation" if init_outside_encoding(&message()) => {
                    Self::EncodingStop { message: message() }
                }
                "generation" => Self::Refused {
                    reason: Refusal::Unsupported,
                    message: message(),
                },
                "capacity" => Self::Refused {
                    reason: Refusal::Capacity,
                    message: message(),
                },
                kind => Self::Fault {
                    kind: kind.to_string(),
                    message: message(),
                },
            },
            other => Self::Fault {
                kind: "output".into(),
                message: format!("unknown result {other:?}"),
            },
        }
    }
}

impl Outcome {
    /// The outcome with `prefix` removed from its message
    fn without_prefix(self, prefix: &str) -> Self {
        let strip = |m: String| m.replace(prefix, "");
        match self {
            Self::Refused { reason, message } => Self::Refused {
                reason,
                message: strip(message),
            },
            Self::Fault { kind, message } => Self::Fault {
                kind,
                message: strip(message),
            },
            Self::EvalError { exit, message } => Self::EvalError {
                exit,
                message: strip(message),
            },
            Self::EncodingStop { message } => Self::EncodingStop {
                message: strip(message),
            },
            other => other,
        }
    }
}

impl fmt::Display for Outcome {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Passed { distinct, .. } => write!(f, "pass distinct={distinct}"),
            Self::Counterexample { exit, what } => {
                write!(f, "counterexample exit={} {what}", *exit as u8)
            }
            Self::EvalError { exit, message } => write!(f, "error exit={exit} {message}"),
            Self::EncodingStop { message } => write!(f, "encoding: {message}"),
            Self::Refused { reason, message } => {
                write!(f, "refused {}: {message}", reason.label())
            }
            Self::Fault { kind, message } => write!(f, "fault {kind}: {message}"),
            Self::Timeout { seconds } => write!(f, "timeout after {seconds}s"),
        }
    }
}

/// The adapter's first output line, read back from a crash diagnostic
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Tagged {
    Refused(Refusal, String),
    EncodingStop(String),
    Fault(String),
    Timeout,
}

/// Finds the adapter's tag line in a diagnostic and parses the outcomes FuzzTLA files as a
/// crash; `None` when the text holds no such line, as for a crash of the adapter itself
pub fn parse_tag(diagnostic: &str) -> Option<Tagged> {
    let line = diagnostic
        .lines()
        .find_map(|l| l.trim().strip_prefix(TAG))?
        .trim();
    if let Some(rest) = line.strip_prefix("refused ") {
        let (label, message) = rest.split_once(':').unwrap_or((rest, ""));
        let (reason, message) = (Refusal::parse(label.trim())?, message.trim().to_string());
        // an earlier adapter filed this stop as a refusal
        if reason == Refusal::Unsupported && init_outside_encoding(&message) {
            return Some(Tagged::EncodingStop(message));
        }
        return Some(Tagged::Refused(reason, message));
    }
    if let Some(rest) = line.strip_prefix("encoding:") {
        return Some(Tagged::EncodingStop(rest.trim().to_string()));
    }
    if let Some(rest) = line.strip_prefix("fault ") {
        return Some(Tagged::Fault(rest.to_string()));
    }
    if line.starts_with("timeout") {
        return Some(Tagged::Timeout);
    }
    None
}

#[derive(Deserialize)]
struct Report {
    result: String,
    exit_code: u8,
    stats: Option<ReportStats>,
    violation: Option<ReportViolation>,
    error: Option<ReportError>,
}

#[derive(Deserialize)]
struct ReportStats {
    generated: u64,
    distinct: u64,
}

#[derive(Default, Deserialize)]
struct ReportViolation {
    kind: Option<String>,
    property: Option<String>,
}

#[derive(Default, Deserialize)]
struct ReportError {
    #[serde(default)]
    kind: String,
    message: Option<String>,
}

/// A generation stop's message that is a Rust panic, or none, as after a signal: warpspec
/// writes "no error message" for a generator that died with nothing on stderr
fn generator_crashed(message: &str) -> bool {
    message.is_empty() || message == "no error message" || message.contains("panicked at")
}

/// A generation stop on an initial value outside the range or shape warpspec inferred for its
/// variable. Init itself produced the value, so the inferred encoding is wrong rather than the
/// spec unsupported, and treating it as a refusal would hide that
fn init_outside_encoding(message: &str) -> bool {
    message.contains("initial value ") && message.contains(" does not fit ")
}

fn one_line(text: &str) -> String {
    text.split_whitespace().collect::<Vec<_>>().join(" ")
}

/// A warpspec binary by absolute path, so the generator beside it can be named
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WarpspecBin(PathBuf);

impl WarpspecBin {
    /// `program` found as a shell would find it: a bare name through `PATH`, any other path
    /// against the working directory
    pub fn resolve(program: &Path) -> Result<Self> {
        Self::resolve_in(program, std::env::var_os("PATH").as_deref())
    }

    fn resolve_in(program: &Path, path_var: Option<&OsStr>) -> Result<Self> {
        let bare = program.components().count() == 1
            && matches!(program.components().next(), Some(Component::Normal(_)));
        if !bare {
            return Ok(Self(util::absolute(program)?));
        }
        let found = path_var
            .into_iter()
            .flat_map(std::env::split_paths)
            .map(|dir| dir.join(program))
            .find(|p| p.is_file())
            .ok_or_else(|| eyre!("{} is not on PATH", program.display()))?;
        Ok(Self(util::absolute(&found)?))
    }

    pub fn path(&self) -> &Path {
        &self.0
    }

    /// The `tla-gpu-gen` built with this binary
    pub fn generator(&self) -> PathBuf {
        self.0.with_file_name("tla-gpu-gen")
    }
}

/// What the adapter runs
#[derive(Clone, Debug)]
pub struct AdapterOpts {
    /// The warpspec binary; `tla-gpu-gen` sits next to it
    pub warpspec: WarpspecBin,
    /// warpspec's cache, whose shared build directory every invocation reuses
    pub cache_dir: PathBuf,
    /// The limit on one check, below FuzzTLA's own timeout so warpspec's builds are stopped
    pub timeout: Duration,
    /// Where to keep each checked module and cfg, under [`archive_key`] and [`cfg_key`]
    pub archive: Option<PathBuf>,
}

/// The archive directory name for a module: the digest of its [`layout_free`] text without
/// EXTENDS lines, which `fuzztla print` and the file FuzzTLA writes lay out differently
pub fn archive_key(module: &str) -> String {
    digest(&layout_free(module, |l| l.starts_with("EXTENDS")))
}

/// The archive directory name for a cfg under its module's: FuzzTLA checks one module text
/// under cfgs that differ in whether they name the property, so the module alone cannot
/// tell which cfg an entry was checked with
pub fn cfg_key(cfg: &str) -> String {
    digest(&layout_free(cfg, |_| false))
}

/// `text` without the lines `skip` picks, with each run of whitespace outside a string
/// literal, line breaks included, made one space. A space can separate two tokens and string
/// contents are values, so neither is dropped
fn layout_free(text: &str, skip: impl Fn(&str) -> bool) -> String {
    let mut out = String::new();
    let mut gap = false;
    for line in text.lines().filter(|l| !skip(l)) {
        // a TLA+ string ends on its line, so a stray quote in a comment cannot carry over
        let mut in_string = false;
        let mut escaped = false;
        for c in line.chars() {
            if in_string {
                if c == '"' && !escaped {
                    in_string = false;
                }
                escaped = !escaped && c == '\\';
            } else if c.is_whitespace() {
                gap = true;
                continue;
            } else if c == '"' {
                in_string = true;
                escaped = false;
            }
            if gap && !out.is_empty() {
                out.push(' ');
            }
            gap = false;
            out.push(c);
        }
        gap = true;
    }
    out
}

fn digest(text: &str) -> String {
    format!("{:x}", Sha256::digest(text.as_bytes()))[..16].to_string()
}

/// The file in an archived check's directory naming the verdict FuzzTLA records for it
pub const ARCHIVED_VERDICT: &str = "verdict";

/// The cfg FuzzTLA wrote, with deadlock checking off: FuzzTLA runs TLC with `-deadlock`,
/// which overrides the cfg, and a generic checker gets the cfg TLC reads
pub fn without_deadlock(cfg: &str) -> String {
    let mut out: String = cfg
        .lines()
        .filter(|l| !l.trim_start().starts_with("CHECK_DEADLOCK"))
        .flat_map(|l| [l, "\n"])
        .collect();
    out.push_str("CHECK_DEADLOCK FALSE\n");
    out
}

/// The `warpspec check` of `module` under `cfg`, with the generator pinned next to
/// `opts.warpspec`: warpspec takes `$WARPSPEC_GEN` before its own directory, and one
/// inherited from the caller could name a checkout's build that changes under a campaign
pub fn warpspec_command(opts: &AdapterOpts, module: &Path, cfg: &Path) -> Command {
    let mut cmd = Command::new(opts.warpspec.path());
    cmd.arg("check")
        .arg(module)
        .arg(cfg)
        .args([
            "--cpu",
            "--threads",
            "1",
            "--json",
            "--no-trace",
            "--no-cache",
        ])
        // 128 MB of fingerprint table: a generated module's steps are bounded, and a full
        // table is a refusal, not a wrong answer
        .args(["--slots", "2^24"])
        .arg("--cache-dir")
        .arg(&opts.cache_dir)
        .env("WARPSPEC_GEN", opts.warpspec.generator())
        .env_remove("WARPSPEC_CACHE_DIR");
    cmd
}

/// Checks `module` under `cfg` with warpspec on one CPU thread
pub fn check(opts: &AdapterOpts, cfg: &Path, module: &Path) -> Result<Outcome> {
    let cfg = &util::absolute(cfg)?;
    let module = &util::absolute(module)?;
    let text = fs::read_to_string(cfg).wrap_err_with(|| format!("read {}", cfg.display()))?;
    let ours = cfg.with_extension("warpspec.cfg");
    let checked = without_deadlock(&text);
    fs::write(&ours, &checked).wrap_err_with(|| format!("write {}", ours.display()))?;
    let kept = match &opts.archive {
        Some(archive) => {
            let source = fs::read_to_string(module)
                .wrap_err_with(|| format!("read {}", module.display()))?;
            let dir = archive.join(archive_key(&source)).join(cfg_key(&checked));
            fs::create_dir_all(&dir).wrap_err_with(|| format!("create {}", dir.display()))?;
            fs::write(dir.join("FuzzInput.tla"), &source)?;
            fs::write(dir.join("FuzzInput.cfg"), &checked)?;
            Some(dir)
        }
        None => None,
    };

    let mut cmd = warpspec_command(opts, module, &ours);
    if let Some(dir) = module.parent() {
        cmd.current_dir(dir);
    }
    // FuzzTLA's scratch directory is gone once the check ends; messages name the file alone
    let dir = module
        .parent()
        .map(|d| format!("{}/", d.display()))
        .unwrap_or_default();
    let outcome = match util::capture(&mut cmd, Some(opts.timeout))? {
        Waited::TimedOut => Outcome::Timeout {
            seconds: opts.timeout.as_secs(),
        },
        Waited::Done(c) => {
            let outcome = Outcome::from_report(&c.stdout, c.status.code());
            match (&outcome, c.status.code()) {
                // a signal or a panic leaves no report, or one the exit status contradicts
                (Outcome::Fault { kind, .. }, code) if kind == "output" || kind == "process" => {
                    Outcome::Fault {
                        kind: "process".into(),
                        message: format!(
                            "warpspec exited with {}: {}",
                            code.map_or_else(|| c.status.to_string(), |c| format!("status {c}")),
                            one_line(&util::tail_lines(&c.stderr, 5))
                        ),
                    }
                }
                _ => outcome,
            }
        }
    };
    let outcome = outcome.without_prefix(&dir);
    if let Some(kept) = kept {
        fs::write(kept.join(ARCHIVED_VERDICT), outcome.verdict().label())?;
    }
    Ok(outcome)
}

#[cfg(test)]
mod tests {
    use super::*;

    const PASS_REPORT: &str = r#"{"result":"ok","exit_code":0,"stats":{"init":1,"distinct":7,"generated":12,"depth":3,"widest_level":2,"seconds":0.1,"distinct_per_s":1.0,"generated_per_s":1.0}}"#;

    #[test]
    fn the_check_runs_the_pinned_generator() {
        let opts = AdapterOpts {
            warpspec: WarpspecBin::resolve(Path::new("/pinned/warpspec")).unwrap(),
            cache_dir: PathBuf::from("/cache"),
            timeout: Duration::from_secs(1),
            archive: None,
        };
        let cmd = warpspec_command(&opts, Path::new("M.tla"), Path::new("M.cfg"));
        let envs: Vec<_> = cmd.get_envs().collect();
        assert!(envs.contains(&(
            "WARPSPEC_GEN".as_ref(),
            Some(Path::new("/pinned/tla-gpu-gen").as_os_str())
        )));
        assert!(envs.contains(&("WARPSPEC_CACHE_DIR".as_ref(), None)));
    }

    #[test]
    fn a_bare_warpspec_is_found_on_path() {
        let dir = tempfile::tempdir().unwrap();
        let bin = dir.path().join("warpspec");
        fs::write(&bin, "").unwrap();
        let path_var = std::env::join_paths([Path::new("/nonexistent"), dir.path()]).unwrap();
        let found = WarpspecBin::resolve_in(Path::new("warpspec"), Some(&path_var)).unwrap();
        assert_eq!(found.path(), bin);
        assert_eq!(found.generator(), dir.path().join("tla-gpu-gen"));
        assert!(WarpspecBin::resolve_in(Path::new("warpspec"), None).is_err());
        // a relative path is taken against the working directory, not PATH
        let relative = WarpspecBin::resolve_in(Path::new("bin/warpspec"), None).unwrap();
        assert_eq!(
            relative.path(),
            std::env::current_dir().unwrap().join("bin/warpspec")
        );
    }

    #[test]
    fn archive_keys_ignore_layout_but_not_tokens_or_strings() {
        let key = archive_key("Init == x = \"a b\"\nNext == x' = <<1, 2>>\n");
        assert_eq!(
            key,
            archive_key("EXTENDS Naturals\nInit ==\n  x = \"a b\"\nNext ==   x' = <<1, 2>>  \n\n")
        );
        assert_ne!(
            key,
            archive_key("Init == x = \"ab\"\nNext == x' = <<1, 2>>\n")
        );
        // a space can separate two tokens
        assert_ne!(archive_key("x = DOMAIN f"), archive_key("x = DOMAINf"));
        // an escaped quote does not end the string
        assert_ne!(
            archive_key("x = \"a\\\" b\""),
            archive_key("x = \"a\\\"b\"")
        );
        assert_ne!(
            cfg_key("CONSTANT C = \"a b\""),
            cfg_key("CONSTANT C = \"ab\"")
        );
        assert_eq!(
            cfg_key("INIT Init\nNEXT Next\n"),
            cfg_key("INIT  Init\r\n\nNEXT Next")
        );
    }

    #[test]
    fn pass_prints_tlc_statistics() {
        let o = Outcome::from_report(PASS_REPORT, Some(0));
        assert_eq!(
            o,
            Outcome::Passed {
                generated: 12,
                distinct: 7
            }
        );
        assert_eq!(o.exit_code(), 0);
        assert_eq!(
            o.render(),
            "warpspec-fuzz: pass distinct=7\n12 states generated, 7 distinct states found, 0 states left on queue.\n"
        );
    }

    #[test]
    fn a_report_the_exit_status_contradicts_is_a_fault() {
        // killed by a signal after printing a complete report
        for status in [None, Some(12)] {
            let o = Outcome::from_report(PASS_REPORT, status);
            assert!(
                matches!(&o, Outcome::Fault { kind, .. } if kind == "process"),
                "{o:?}"
            );
            assert_eq!(o.exit_code(), EXIT_FAULT);
        }
    }

    #[test]
    fn refusals_round_trip_through_the_tag_line() {
        let o = Outcome::from_report(
            r#"{"result":"stopped","exit_code":1,"error":{"kind":"generation","message":"unsupported:\n  RandomElement","hint":null}}"#,
            Some(1),
        );
        assert_eq!(o.exit_code(), EXIT_REFUSED);
        let diagnostic = format!("warpspec exited with status 1\n{}", o.render());
        assert_eq!(
            parse_tag(&diagnostic),
            Some(Tagged::Refused(
                Refusal::Unsupported,
                "unsupported: RandomElement".into()
            ))
        );
    }

    #[test]
    fn generator_panic_is_a_fault_not_a_refusal() {
        let o = Outcome::from_report(
            r#"{"result":"stopped","exit_code":1,"error":{"kind":"generation","message":"thread 'main' panicked at gen/src/ty.rs:12:5:\nindex out of bounds\nnote: run with `RUST_BACKTRACE=1`","hint":null}}"#,
            Some(1),
        );
        assert!(
            matches!(&o, Outcome::Fault { kind, message } if kind == "generator" && message.contains("index out of bounds")),
            "{o:?}"
        );
        assert_eq!(o.exit_code(), EXIT_FAULT);
        let killed = Outcome::from_report(
            r#"{"result":"stopped","exit_code":1,"error":{"kind":"generation","message":"","hint":null}}"#,
            Some(1),
        );
        assert!(matches!(killed, Outcome::Fault { .. }), "{killed:?}");
        // the warpspec command line's text for a generator that died with nothing on stderr
        let silent = Outcome::from_report(
            r#"{"result":"stopped","exit_code":1,"error":{"kind":"generation","message":"no error message","hint":null}}"#,
            Some(1),
        );
        assert!(matches!(silent, Outcome::Fault { .. }), "{silent:?}");
    }

    #[test]
    fn encoding_stop_is_no_tlc_failure() {
        let o = Outcome::from_report(
            r#"{"result":"error","exit_code":75,"error":{"kind":"encoding_overflow","message":"Encoding overflow"}}"#,
            Some(75),
        );
        assert_eq!(
            o,
            Outcome::EncodingStop {
                message: "Encoding overflow".into()
            }
        );
        // outside TLC's table, so FuzzTLA never compares it with TLC's failures
        assert_eq!(o.exit_code(), EXIT_ENCODING);
        let diagnostic = format!("warpspec exited with status 5\n{}", o.render());
        assert_eq!(
            parse_tag(&diagnostic),
            Some(Tagged::EncodingStop("Encoding overflow".into()))
        );
        // the same stop in the first state, which warpspec reports as a generation stop
        let init = Outcome::from_report(
            r#"{"result":"stopped","exit_code":1,"error":{"kind":"generation","message":"unsupported:\n  initial value 7 does not fit Int { lo: Some(0), hi: Some(1), lo_c: false, hi_c: false }","hint":null}}"#,
            Some(1),
        );
        assert!(
            matches!(&init, Outcome::EncodingStop { message } if message.contains("initial value 7")),
            "{init:?}"
        );
        assert_eq!(init.exit_code(), EXIT_ENCODING);
        // as an earlier adapter tagged it
        assert_eq!(
            parse_tag(
                "warpspec-fuzz: refused unsupported: initial value 7 does not fit Int { lo: Some(0), hi: Some(1) }"
            ),
            Some(Tagged::EncodingStop(
                "initial value 7 does not fit Int { lo: Some(0), hi: Some(1) }".into()
            ))
        );
        // an invariant that fails to evaluate stays TLC's 76
        let inv = Outcome::from_report(
            r#"{"result":"error","exit_code":76,"error":{"kind":"evaluation","message":"Evaluating invariant Inv failed"}}"#,
            Some(76),
        );
        assert_eq!(inv.exit_code(), 76);
    }

    #[test]
    fn temporal_violation_is_tlc_liveness() {
        let o = Outcome::from_report(
            r#"{"result":"violation","exit_code":13,"violation":{"kind":"temporal","property":"Liveness","lasso":null}}"#,
            Some(13),
        );
        assert_eq!(o.exit_code(), 13);
    }

    #[test]
    fn deadlock_checking_is_always_off() {
        assert_eq!(
            without_deadlock("SPECIFICATION Spec\nCHECK_DEADLOCK TRUE\n"),
            "SPECIFICATION Spec\nCHECK_DEADLOCK FALSE\n"
        );
    }
}
