//! Reading a FuzzTLA corpus: each entry's stage records, merged over every directory a copy
//! of it sits in, classified against TLC, and written as results
//!
//! An entry is a CBOR map whose `stages` table holds one record per stage, keyed `tlc`,
//! `apalache`, `generic` and so on. FuzzTLA writes no verdict comparison for a crash, so a
//! refusal, which the adapter reports as a crash, is read back from the adapter's tag line in
//! the `.stacktrace` sidecar next to the crashed copy

use std::collections::BTreeMap;
use std::fmt;
use std::fs::{self, File};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Duration;

use color_eyre::eyre::{Context, Result, bail, eyre};
use serde::{Deserialize, Serialize};
use serde_json::json;

use super::adapter::{self, AdapterOpts, Outcome, Refusal, Tagged};
use super::setup::FUZZTLA_REV;
use super::{Tools, archive_dir};
use crate::util::{self, Waited};

/// A checker's verdict, as FuzzTLA records it
#[derive(Clone, Copy, Debug, PartialEq, Eq, Deserialize, Serialize)]
#[serde(rename_all = "lowercase")]
pub enum Verdict {
    Pass,
    Counterexample,
    Fail,
    Crashed,
}

impl Verdict {
    pub fn label(self) -> &'static str {
        match self {
            Self::Pass => "pass",
            Self::Counterexample => "counterexample",
            Self::Fail => "fail",
            Self::Crashed => "crashed",
        }
    }
}

/// One stage record of an entry
#[derive(Clone, Debug, Deserialize)]
pub struct StageRecord {
    pub verdict: Verdict,
    pub code: Option<i64>,
    pub detail: Option<String>,
    pub metrics: Option<Metrics>,
}

#[derive(Clone, Debug, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct Metrics {
    pub phase: Option<String>,
    pub distinct_states: Option<u64>,
}

/// Why a checker failed, in the groups TLC's exit codes name
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Failure {
    /// The spec or cfg was rejected before any state was explored (150, 151)
    Rejected,
    /// An expression failed to evaluate during the search (75 to 77)
    Evaluation,
    /// Any other code, or none
    Other,
}

impl Failure {
    pub fn of(code: Option<i64>) -> Self {
        match code {
            Some(150 | 151) => Self::Rejected,
            Some(75..=77) => Self::Evaluation,
            _ => Self::Other,
        }
    }
}

impl StageRecord {
    /// The failure code and detail, such as `150 The property of Prop is equal to FALSE`
    pub fn says(&self) -> String {
        let code = self.code.map(|c| c.to_string());
        [code, self.detail.clone()]
            .into_iter()
            .flatten()
            .collect::<Vec<_>>()
            .join(" ")
    }

    /// The distinct states of a search that completed, which FuzzTLA compares
    pub fn complete_distinct(&self) -> Option<u64> {
        let m = self.metrics.as_ref()?;
        (m.phase.as_deref() == Some("complete"))
            .then_some(m.distinct_states)
            .flatten()
    }
}

#[derive(Deserialize)]
struct Envelope {
    #[serde(default)]
    stages: BTreeMap<String, StageRecord>,
}

/// One corpus entry, every copy merged
#[derive(Clone, Debug)]
pub struct Entry {
    pub hash: String,
    /// The directories holding a copy, such as `02gen-crash`
    pub dirs: Vec<String>,
    pub tlc: Option<StageRecord>,
    pub apalache: Option<StageRecord>,
    pub warpspec: Option<StageRecord>,
    /// The diagnostic FuzzTLA kept for a warpspec crash
    pub warpspec_crash: Option<String>,
    /// A copy of the entry, for `fuzztla print`
    pub file: PathBuf,
}

/// How warpspec's answer on an entry compares with TLC's
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Class {
    /// warpspec has no record: the parser rejected the entry, it matched a known-defect
    /// signature, or the run stopped before warpspec checked it
    Unchecked,
    /// Same verdict, for two failures the same kind of failure, and for two completed
    /// searches the same distinct-state count
    Agree,
    /// warpspec declined the entry; never counted as agreement
    Refused(Refusal),
    /// warpspec stopped on `encoding_overflow` where TLC's evaluation failed. warpspec raises
    /// it for a failed action as well as for a value outside its encoding, so this may be the
    /// same error or an encoding limit; never counted as agreement
    EncodingUnconfirmed,
    /// TLC rejected a constantly FALSE invariant, and warpspec's counterexample is matched by
    /// Apalache's, which confirms the module has a state violating it
    Settled(Mismatch),
    /// warpspec ran past the adapter's limit
    Timeout,
    /// TLC crashed or timed out, so there is nothing to compare against
    TlcInconclusive,
    /// warpspec and TLC answer differently, or TLC gave no verdict to compare: a candidate bug
    Disagree(Mismatch),
    /// warpspec itself failed: a build failure, a runner or generator crash, unreadable output
    Fault(String),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Mismatch {
    /// `tlc_says` is TLC's failure code and detail, which tells TLC's own rejections apart
    Verdict {
        tlc: Verdict,
        warpspec: Verdict,
        tlc_says: String,
    },
    StateCount {
        tlc: u64,
        warpspec: u64,
    },
    /// Both failed, for different reasons: one rejected the spec where the other's
    /// evaluation failed
    Failure {
        tlc: Failure,
        warpspec: Failure,
        tlc_says: String,
    },
    /// warpspec stopped on `encoding_overflow` where TLC passed, found a counterexample or
    /// rejected the spec
    EncodingStop {
        tlc: Verdict,
        tlc_says: String,
    },
}

impl Class {
    pub fn label(&self) -> String {
        match self {
            Self::Unchecked => "unchecked".into(),
            Self::Agree => "agree".into(),
            Self::Refused(r) => format!("refused/{}", r.label()),
            Self::EncodingUnconfirmed => "encoding_unconfirmed".into(),
            Self::Settled(_) => "settled".into(),
            Self::Timeout => "timeout".into(),
            Self::TlcInconclusive => "tlc_inconclusive".into(),
            Self::Disagree(_) => "disagree".into(),
            Self::Fault(_) => "fault".into(),
        }
    }

    /// A candidate bug: any disagreement, or a failure of warpspec itself
    pub fn is_bug(&self) -> bool {
        matches!(self, Self::Disagree(_) | Self::Fault(_))
    }

    /// The disagreement's triage label, empty for other classes
    pub fn triage(&self) -> &'static str {
        match self {
            Self::Disagree(m) | Self::Settled(m) => m.triage().label(),
            _ => "",
        }
    }
}

/// A disagreement's known cause
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Triage {
    /// TLC rejects an invariant that is constantly FALSE (code 150) before the search, where
    /// warpspec reports a counterexample, an evaluation error or an encoding stop; `fuzz
    /// recheck` compares the two without that invariant
    TlcRejectsFalseInvariant,
    /// The same for a constantly FALSE property, which also leaves TLC no verdict on the
    /// invariant
    TlcRejectsFalseProperty,
    /// TLC's 32-bit integers overflowed, so it gives no verdict to compare with
    TlcIntegerLimit,
    /// Both failed, one rejecting the spec where the other's evaluation failed
    FailureKind,
    /// warpspec stopped on `encoding_overflow` where TLC gave a verdict
    EncodingStop,
    /// Any other verdict mismatch
    Verdict,
    /// Both passed with different distinct-state counts
    StateCount,
}

impl Triage {
    pub fn label(self) -> &'static str {
        match self {
            Self::TlcRejectsFalseInvariant => "tlc_rejects_false_invariant",
            Self::TlcRejectsFalseProperty => "tlc_rejects_false_property",
            Self::TlcIntegerLimit => "tlc_integer_limit",
            Self::FailureKind => "failure_kind",
            Self::EncodingStop => "encoding_stop",
            Self::Verdict => "verdict",
            Self::StateCount => "state_count",
        }
    }
}

impl Mismatch {
    /// What TLC rejected as constantly FALSE, when warpspec's answer may come from the rest of
    /// the spec: a counterexample, an evaluation error or an encoding stop. A warpspec pass
    /// against a FALSE invariant or property is wrong outright, so it is no such case
    pub fn rejected_false(&self) -> Option<Rejected> {
        let tlc_says = match self {
            Self::Verdict {
                tlc: Verdict::Fail,
                warpspec: Verdict::Counterexample,
                tlc_says,
            }
            | Self::Failure {
                tlc: Failure::Rejected,
                warpspec: Failure::Evaluation,
                tlc_says,
            }
            | Self::EncodingStop {
                tlc: Verdict::Fail,
                tlc_says,
            } => tlc_says,
            _ => return None,
        };
        rejects_false(tlc_says)
    }

    /// Sorts a disagreement by its known cause
    pub fn triage(&self) -> Triage {
        match self.rejected_false() {
            Some(Rejected::Invariant(_)) => return Triage::TlcRejectsFalseInvariant,
            Some(Rejected::Property(_)) => return Triage::TlcRejectsFalseProperty,
            None => {}
        }
        match self {
            Self::StateCount { .. } => Triage::StateCount,
            Self::Failure { .. } => Triage::FailureKind,
            Self::EncodingStop { .. } => Triage::EncodingStop,
            Self::Verdict {
                tlc: Verdict::Fail,
                tlc_says,
                ..
            } if tlc_says.contains("TLC can't handle a number this big") => Triage::TlcIntegerLimit,
            Self::Verdict { .. } => Triage::Verdict,
        }
    }
}

/// What TLC's code 150 says is constantly FALSE: the invariant or property it names, or, for
/// "The spec is trivially false because FALSE is false.", an unnamed property
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Rejected {
    Invariant(String),
    Property(Option<String>),
}

impl Rejected {
    /// The cfg without what TLC rejected; every PROPERTY line for an unnamed property
    pub fn remove_from(&self, cfg: &str) -> String {
        cfg.lines()
            .filter(|l| {
                let words: Vec<&str> = l.split_whitespace().collect();
                !match self {
                    Self::Invariant(name) => words == ["INVARIANT", name.as_str()],
                    Self::Property(Some(name)) => words == ["PROPERTY", name.as_str()],
                    Self::Property(None) => words.first() == Some(&"PROPERTY"),
                }
            })
            .flat_map(|l| [l, "\n"])
            .collect()
    }
}

/// Reads TLC's code 150 for a constantly FALSE invariant ("The invariant of Inv is equal to
/// FALSE") or property ("The property of Prop is equal to FALSE", or "The spec is trivially
/// false because FALSE is false." for one TLC reduces to FALSE)
fn rejects_false(tlc_says: &str) -> Option<Rejected> {
    let what = tlc_says.strip_prefix("150 ")?;
    let named = |kind: &str| {
        what.strip_prefix(kind)?
            .strip_suffix(" is equal to FALSE")
            .map(str::to_string)
    };
    if let Some(name) = named("The invariant of ") {
        Some(Rejected::Invariant(name))
    } else if let Some(name) = named("The property of ") {
        Some(Rejected::Property(Some(name)))
    } else if what == "The spec is trivially false because FALSE is false." {
        Some(Rejected::Property(None))
    } else {
        None
    }
}

impl fmt::Display for Mismatch {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Verdict {
                tlc,
                warpspec,
                tlc_says,
            } => {
                write!(f, "TLC {} but warpspec {}", tlc.label(), warpspec.label())?;
                if !tlc_says.is_empty() {
                    write!(f, " (TLC: {tlc_says})")?;
                }
                Ok(())
            }
            Self::StateCount { tlc, warpspec } => {
                write!(f, "TLC found {tlc} distinct states but warpspec {warpspec}")
            }
            Self::Failure {
                tlc,
                warpspec,
                tlc_says,
            } => write!(
                f,
                "TLC failed ({tlc:?}) but warpspec failed ({warpspec:?}) (TLC: {tlc_says})"
            ),
            Self::EncodingStop { tlc, tlc_says } => {
                write!(
                    f,
                    "TLC {} but warpspec stopped on encoding_overflow",
                    tlc.label()
                )?;
                if !tlc_says.is_empty() {
                    write!(f, " (TLC: {tlc_says})")?;
                }
                Ok(())
            }
        }
    }
}

/// Compares warpspec's record of an entry with TLC's
pub fn classify(e: &Entry) -> Class {
    let Some(w) = &e.warpspec else {
        return Class::Unchecked;
    };
    let tlc = e.tlc.as_ref().filter(|t| t.verdict != Verdict::Crashed);
    if w.verdict == Verdict::Crashed {
        let diagnostic = e.warpspec_crash.as_deref().unwrap_or("");
        return match adapter::parse_tag(diagnostic) {
            Some(Tagged::Refused(r, _)) => Class::Refused(r),
            Some(Tagged::Timeout) => Class::Timeout,
            Some(Tagged::Fault(m)) => Class::Fault(m),
            Some(Tagged::EncodingStop(_)) => match tlc {
                None => Class::TlcInconclusive,
                Some(t) if Failure::of(t.code) == Failure::Evaluation => Class::EncodingUnconfirmed,
                Some(t) => Class::Disagree(Mismatch::EncodingStop {
                    tlc: t.verdict,
                    tlc_says: t.says(),
                }),
            },
            // FuzzTLA's own limit, or the memory scope, stopped the adapter
            None if diagnostic.contains("timed out") => Class::Timeout,
            None => Class::Fault(format!(
                "no adapter outcome: {}",
                diagnostic.lines().next().unwrap_or("no diagnostic")
            )),
        };
    }
    let Some(t) = tlc else {
        return Class::TlcInconclusive;
    };
    if t.verdict != w.verdict {
        let m = Mismatch::Verdict {
            tlc: t.verdict,
            warpspec: w.verdict,
            tlc_says: t.says(),
        };
        let apalache_agrees = e
            .apalache
            .as_ref()
            .is_some_and(|a| a.verdict == Verdict::Counterexample);
        if matches!(m.rejected_false(), Some(Rejected::Invariant(_))) && apalache_agrees {
            return Class::Settled(m);
        }
        return Class::Disagree(m);
    }
    if t.verdict == Verdict::Fail {
        let (tlc, warpspec) = (Failure::of(t.code), Failure::of(w.code));
        if tlc != warpspec {
            return Class::Disagree(Mismatch::Failure {
                tlc,
                warpspec,
                tlc_says: t.says(),
            });
        }
    }
    match (t.complete_distinct(), w.complete_distinct()) {
        (Some(tlc), Some(warpspec)) if t.verdict == Verdict::Pass && tlc != warpspec => {
            Class::Disagree(Mismatch::StateCount { tlc, warpspec })
        }
        _ => Class::Agree,
    }
}

/// Every entry of a corpus
pub struct Corpus {
    pub entries: Vec<Entry>,
}

impl Corpus {
    pub fn read(dir: &Path) -> Result<Self> {
        let mut by_hash: BTreeMap<String, Entry> = BTreeMap::new();
        let mut subdirs: Vec<_> = fs::read_dir(dir)
            .wrap_err_with(|| format!("read {}", dir.display()))?
            .filter_map(|d| d.ok())
            .filter(|d| d.path().is_dir())
            .map(|d| d.file_name().to_string_lossy().into_owned())
            .filter(|n| n.starts_with(|c: char| c.is_ascii_digit()))
            .collect();
        subdirs.sort();
        for sub in subdirs {
            for file in fs::read_dir(dir.join(&sub))?.filter_map(|d| d.ok()) {
                let path = file.path();
                if path.extension().is_none_or(|x| x != "cbor") {
                    continue;
                }
                let hash = path
                    .file_stem()
                    .unwrap_or_default()
                    .to_string_lossy()
                    .into_owned();
                // a run moves entries while this reads, so a vanished copy is skipped
                let Ok(f) = File::open(&path) else { continue };
                let env: Envelope = ciborium::from_reader(f)
                    .map_err(|e| eyre!("decode {}: {e}", path.display()))?;
                let entry = by_hash.entry(hash.clone()).or_insert_with(|| Entry {
                    hash,
                    dirs: Vec::new(),
                    tlc: None,
                    apalache: None,
                    warpspec: None,
                    warpspec_crash: None,
                    file: path.clone(),
                });
                entry.dirs.push(sub.clone());
                for (stage, record) in env.stages {
                    let slot = match stage.as_str() {
                        "tlc" => &mut entry.tlc,
                        "apalache" => &mut entry.apalache,
                        "generic" => &mut entry.warpspec,
                        _ => continue,
                    };
                    // a crashed copy of a stage never replaces a copy with a verdict
                    if slot.as_ref().is_none_or(|s| s.verdict == Verdict::Crashed) {
                        *slot = Some(record);
                    }
                }
                if sub == "02gen-crash" {
                    entry.warpspec_crash =
                        fs::read_to_string(path.with_extension("stacktrace")).ok();
                }
            }
        }
        Ok(Self {
            entries: by_hash.into_values().collect(),
        })
    }

    /// The entry whose hash starts with `prefix`
    pub fn find(self, prefix: &str) -> Result<Entry> {
        let mut found = self
            .entries
            .into_iter()
            .filter(|e| e.hash.starts_with(prefix));
        match (found.next(), found.next()) {
            (Some(e), None) => Ok(e),
            (None, _) => bail!("no entry starts with {prefix}"),
            (Some(_), Some(_)) => bail!("more than one entry starts with {prefix}"),
        }
    }
}

/// The module and cfg warpspec checked for `entry`, from the adapter's archive: FuzzTLA
/// keeps no cfg, and whether it names a property follows its generator's state, which the
/// module does not show
pub fn extract(tools: &Tools, corpus: &Path, entry: &Entry, out: &Path) -> Result<()> {
    let mut cmd = tools.fuzztla();
    cmd.arg("print")
        .arg(format!("--corpus={}", corpus.display()))
        .arg("--spec")
        .arg(&entry.file);
    let printed = util::capture_now(&mut cmd)?;
    if !printed.status.success() {
        bail!("fuzztla print {}: {}", entry.hash, printed.stderr);
    }
    let checked = archive_dir(corpus).join(adapter::archive_key(&printed.stdout));
    if !checked.join("FuzzInput.cfg").is_file() {
        bail!(
            "{} has no archived check in {}; the adapter archives with --archive, which `fuzz init` sets",
            entry.hash,
            checked.display()
        );
    }
    fs::create_dir_all(out)?;
    for file in ["FuzzInput.tla", "FuzzInput.cfg"] {
        fs::copy(checked.join(file), out.join(file))
            .wrap_err_with(|| format!("copy {}", checked.join(file).display()))?;
    }
    Ok(())
}

/// A refusal message with its line numbers and the values after an evaluation error
/// elided, so messages that differ only there group together
fn reason_key(message: &str) -> String {
    let mut key: String = message
        .split("evaluation error:")
        .next()
        .unwrap_or(message)
        .chars()
        .map(|c| if c.is_ascii_digit() { '#' } else { c })
        .collect();
    if message.contains("evaluation error:") {
        key.push_str("evaluation error: …");
    }
    util::first_chars(&key, 120).to_string()
}

/// The campaign's counts
#[derive(Debug, Default, Serialize)]
pub struct Summary {
    pub corpus: String,
    pub fuzztla_rev: String,
    pub entries: usize,
    /// Entries warpspec gave an answer or a refusal for
    pub checked: usize,
    pub agree: usize,
    pub refused: BTreeMap<String, usize>,
    /// Encoding stops where TLC's evaluation failed too
    pub encoding_unconfirmed: usize,
    /// FALSE invariants TLC rejected, with Apalache's counterexample matching warpspec's
    pub settled: usize,
    pub timeout: usize,
    pub tlc_inconclusive: usize,
    pub disagree: usize,
    /// Disagreements by [`Mismatch::triage`]
    pub disagree_by_triage: BTreeMap<String, usize>,
    /// Disagreements plus faults
    pub candidate_bugs: usize,
    pub fault: usize,
    pub unchecked: usize,
    /// warpspec's verdicts against TLC's, for entries both answered
    pub verdicts: BTreeMap<String, usize>,
    /// Refusals by TLC's verdict on the same entry: a refusal where TLC errors too costs no
    /// comparison TLC could have answered
    pub refused_by_tlc: BTreeMap<String, usize>,
    /// The commonest refusal messages, numbers and long values elided
    pub refusal_reasons: Vec<(String, usize)>,
}

impl fmt::Display for Summary {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let refused: usize = self.refused.values().sum();
        write!(
            f,
            "{} entries, {} checked: {} agree, {} refused {:?}, {} encoding unconfirmed, {} settled, {} disagree {:?}, {} fault, {} timeout, {} TLC inconclusive, {} unchecked; {} candidate bugs",
            self.entries,
            self.checked,
            self.agree,
            refused,
            self.refused,
            self.encoding_unconfirmed,
            self.settled,
            self.disagree,
            self.disagree_by_triage,
            self.fault,
            self.timeout,
            self.tlc_inconclusive,
            self.unchecked,
            self.candidate_bugs
        )
    }
}

/// Classifies every entry, then writes `summary.json`, `entries.tsv` and, for each candidate
/// bug, the module and cfg under `bugs/<hash prefix>/`
pub fn report(tools: &Tools, corpus: &Path, out: &Path) -> Result<Summary> {
    let read = Corpus::read(corpus)?;
    let mut summary = Summary {
        corpus: corpus
            .file_name()
            .unwrap_or_default()
            .to_string_lossy()
            .into_owned(),
        fuzztla_rev: FUZZTLA_REV.into(),
        entries: read.entries.len(),
        ..Summary::default()
    };
    let mut rows = vec![
        "hash\tclass\ttriage\ttlc\tapalache\twarpspec\ttlc_code\twarpspec_code\ttlc_distinct\twarpspec_distinct\tdetail"
            .to_string(),
    ];
    let mut bugs = Vec::new();
    let mut reasons: BTreeMap<String, usize> = BTreeMap::new();
    for e in &read.entries {
        let class = classify(e);
        match &class {
            Class::Unchecked => summary.unchecked += 1,
            Class::Agree => summary.agree += 1,
            Class::Refused(r) => {
                *summary.refused.entry(r.label().into()).or_default() += 1;
                let tlc = e.tlc.as_ref().map_or("none", |t| t.verdict.label());
                *summary.refused_by_tlc.entry(tlc.into()).or_default() += 1;
                if let Some(Tagged::Refused(_, m)) =
                    e.warpspec_crash.as_deref().and_then(adapter::parse_tag)
                {
                    *reasons.entry(reason_key(&m)).or_default() += 1;
                }
            }
            Class::EncodingUnconfirmed => summary.encoding_unconfirmed += 1,
            Class::Settled(_) => summary.settled += 1,
            Class::Timeout => summary.timeout += 1,
            Class::TlcInconclusive => summary.tlc_inconclusive += 1,
            Class::Disagree(m) => {
                summary.disagree += 1;
                *summary
                    .disagree_by_triage
                    .entry(m.triage().label().into())
                    .or_default() += 1;
            }
            Class::Fault(_) => summary.fault += 1,
        }
        if class != Class::Unchecked {
            summary.checked += 1;
        }
        let verdict = |s: &Option<StageRecord>| s.as_ref().map_or("-", |s| s.verdict.label());
        if let (Some(t), Some(w)) = (&e.tlc, &e.warpspec)
            && t.verdict != Verdict::Crashed
            && w.verdict != Verdict::Crashed
        {
            *summary
                .verdicts
                .entry(format!(
                    "tlc {} / warpspec {}",
                    t.verdict.label(),
                    w.verdict.label()
                ))
                .or_default() += 1;
        }
        let detail = match &class {
            Class::Disagree(m) | Class::Settled(m) => m.to_string(),
            Class::Fault(m) => m.clone(),
            Class::Refused(_) => e
                .warpspec_crash
                .as_deref()
                .and_then(adapter::parse_tag)
                .and_then(|t| match t {
                    Tagged::Refused(_, m) => Some(m),
                    _ => None,
                })
                .unwrap_or_default(),
            _ => String::new(),
        };
        let distinct = |s: &Option<StageRecord>| {
            s.as_ref()
                .and_then(StageRecord::complete_distinct)
                .map_or("-".to_string(), |d| d.to_string())
        };
        let code = |s: &Option<StageRecord>| {
            s.as_ref()
                .and_then(|s| s.code)
                .map_or("-".to_string(), |c| c.to_string())
        };
        rows.push(format!(
            "{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}",
            e.hash,
            class.label(),
            class.triage(),
            verdict(&e.tlc),
            verdict(&e.apalache),
            verdict(&e.warpspec),
            code(&e.tlc),
            code(&e.warpspec),
            distinct(&e.tlc),
            distinct(&e.warpspec),
            util::first_chars(&detail.replace(['\t', '\n'], " "), 200)
        ));
        if class.is_bug() {
            summary.candidate_bugs += 1;
            bugs.push((e, class));
        }
    }

    let mut reasons: Vec<_> = reasons.into_iter().collect();
    reasons.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));
    reasons.truncate(25);
    summary.refusal_reasons = reasons;

    fs::create_dir_all(out)?;
    util::write_lines(&out.join("entries.tsv"), &rows)?;
    // an entry a newer triage no longer counts as a bug must not keep its old extract
    let bugs_dir = out.join("bugs");
    if bugs_dir.exists() {
        fs::remove_dir_all(&bugs_dir).wrap_err_with(|| format!("clear {}", bugs_dir.display()))?;
    }
    let bug_list: Vec<_> = bugs
        .iter()
        .map(|(e, class)| {
            let dir = out.join("bugs").join(&e.hash[..12]);
            let extracted = extract(tools, corpus, e, &dir);
            json!({
                "hash": e.hash,
                "class": class.label(),
                "triage": class.triage(),
                "detail": match class {
                    Class::Disagree(m) => m.to_string(),
                    Class::Fault(m) => m.clone(),
                    _ => String::new(),
                },
                "apalache": e.apalache.as_ref().map(|s| s.verdict.label()),
                "dir": extracted.as_ref().ok().map(|_| dir.strip_prefix(out).unwrap_or(&dir).display().to_string()),
                "extract_error": extracted.err().map(|e| e.to_string()),
            })
        })
        .collect();
    let mut value = serde_json::to_value(&summary)?;
    value["bugs"] = json!(bug_list);
    fs::write(
        out.join("summary.json"),
        serde_json::to_string_pretty(&value)? + "\n",
    )?;
    Ok(summary)
}

/// `fuzz recheck`: reruns TLC and warpspec on every candidate where TLC rejected a constantly
/// FALSE invariant or property, without it, and classifies the pair as `fuzz report` would;
/// writes `recheck.tsv` beside the report, whose `bugs/` holds the modules
pub fn recheck(root: &Path, tools: &Tools, corpus: &Path, out: &Path) -> Result<String> {
    let jar = root.join("tools/tla2tools.jar");
    if !jar.is_file() {
        bail!("{} is missing", jar.display());
    }
    // the campaign's own build, since target-fuzz may have been rebuilt from another commit
    let warpspec = super::bin_dir(corpus).join("warpspec");
    if !warpspec.is_file() {
        bail!(
            "{} is missing; the corpus was not made by `fuzz init`",
            warpspec.display()
        );
    }
    let scratch = util::cache_dir()?.join("fuzz-recheck");
    let opts = AdapterOpts {
        warpspec,
        cache_dir: util::cache_dir()?.join("fuzz-warpspec-cache"),
        timeout: Duration::from_secs(240),
        archive: None,
    };
    let mut rows =
        vec!["hash\ttriage\tremoved\ttlc\ttlc_code\twarpspec\tclass\trecheck_triage".to_string()];
    let mut counts: BTreeMap<String, usize> = BTreeMap::new();
    for e in Corpus::read(corpus)?.entries {
        let Class::Disagree(m) = classify(&e) else {
            continue;
        };
        let Some(rejected) = m.rejected_false() else {
            continue;
        };
        let short = &e.hash[..12];
        let bug = out.join("bugs").join(short);
        let dir = scratch.join(short);
        if dir.exists() {
            fs::remove_dir_all(&dir)?;
        }
        fs::create_dir_all(&dir)?;
        let cfg = super::read(&bug.join("FuzzInput.cfg"))?;
        fs::copy(bug.join("FuzzInput.tla"), dir.join("FuzzInput.tla"))
            .wrap_err_with(|| format!("copy {}", bug.display()))?;
        fs::write(dir.join("FuzzInput.cfg"), rejected.remove_from(&cfg))?;

        let tlc = run_tlc(tools, &jar, &dir)?;
        let outcome = adapter::check(
            &opts,
            &dir.join("FuzzInput.cfg"),
            &dir.join("FuzzInput.tla"),
        )?;
        let (warpspec, crash) = stage_of(&outcome);
        let mut class = classify(&Entry {
            hash: e.hash.clone(),
            dirs: Vec::new(),
            tlc: Some(tlc.clone()),
            apalache: None,
            warpspec: Some(warpspec),
            warpspec_crash: crash,
            file: dir.clone(),
        });
        // warpspec's counterexample needs a state to violate the FALSE invariant or property
        // with; TLC finding none shows it was wrong
        let original = e.warpspec.as_ref().map(|w| w.verdict);
        if original == Some(Verdict::Counterexample) && tlc.complete_distinct() == Some(0) {
            class = Class::Disagree(Mismatch::Verdict {
                tlc: Verdict::Pass,
                warpspec: Verdict::Counterexample,
                tlc_says: "no reachable state".into(),
            });
        }
        *counts.entry(class.label()).or_default() += 1;
        rows.push(format!(
            "{short}\t{}\t{}\t{}\t{}\t{}\t{}\t{}",
            m.triage().label(),
            match &rejected {
                Rejected::Invariant(n) => format!("INVARIANT {n}"),
                Rejected::Property(Some(n)) => format!("PROPERTY {n}"),
                Rejected::Property(None) => "every PROPERTY".into(),
            },
            tlc.verdict.label(),
            tlc.code.map_or("-".into(), |c| c.to_string()),
            outcome.to_string().replace(['\t', '\n'], " "),
            class.label(),
            class.triage(),
        ));
        fs::remove_dir_all(&dir)?;
    }
    util::write_lines(&out.join("recheck.tsv"), &rows)?;
    Ok(format!("rechecked {}: {counts:?}", rows.len() - 1))
}

/// TLC's command-line verdict on `dir`'s FuzzInput, read as FuzzTLA reads TLC's exit status
fn run_tlc(tools: &Tools, jar: &Path, dir: &Path) -> Result<StageRecord> {
    let mut cmd = Command::new(tools.jdk().join("bin/java"));
    cmd.arg("-cp")
        .arg(jar)
        .args(["tlc2.TLC", "-workers", "1", "-deadlock", "-metadir"])
        .arg(dir.join("meta"))
        .args(["-config", "FuzzInput.cfg", "FuzzInput.tla"])
        .current_dir(dir);
    let c = match util::capture(&mut cmd, Some(Duration::from_secs(600)))? {
        Waited::Done(c) => c,
        Waited::TimedOut => {
            return Ok(StageRecord {
                verdict: Verdict::Crashed,
                code: None,
                detail: Some("timed out".into()),
                metrics: None,
            });
        }
    };
    let code = c.status.code();
    let verdict = match code {
        Some(0) => Verdict::Pass,
        Some(10..=14) => Verdict::Counterexample,
        Some(75..=77 | 150 | 151) => Verdict::Fail,
        _ => Verdict::Crashed,
    };
    let distinct = c.stdout.lines().rev().find_map(|l| {
        let (_, rest) = l.split_once(" states generated, ")?;
        rest.split_once(" distinct states found")?
            .0
            .trim()
            .parse()
            .ok()
    });
    let detail = c
        .stdout
        .lines()
        .find_map(|l| l.strip_prefix("Error: "))
        .map(str::to_string);
    Ok(StageRecord {
        verdict,
        code: code.map(i64::from),
        detail,
        metrics: Some(Metrics {
            phase: (verdict == Verdict::Pass).then(|| "complete".to_string()),
            distinct_states: distinct,
        }),
    })
}

/// The stage record FuzzTLA would keep for the adapter's outcome, and the diagnostic of one
/// it files as a crash
fn stage_of(outcome: &Outcome) -> (StageRecord, Option<String>) {
    let record = |verdict, code: u8, distinct: Option<u64>| StageRecord {
        verdict,
        code: Some(i64::from(code)),
        detail: None,
        metrics: distinct.map(|d| Metrics {
            phase: Some("complete".into()),
            distinct_states: Some(d),
        }),
    };
    match outcome {
        Outcome::Passed { distinct, .. } => (record(Verdict::Pass, 0, Some(*distinct)), None),
        Outcome::Counterexample { exit, .. } => {
            (record(Verdict::Counterexample, *exit as u8, None), None)
        }
        Outcome::EvalError { exit, .. } => (record(Verdict::Fail, *exit, None), None),
        _ => (
            record(Verdict::Crashed, outcome.exit_code(), None),
            Some(outcome.render()),
        ),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn record(verdict: Verdict, distinct: Option<u64>) -> StageRecord {
        StageRecord {
            verdict,
            code: None,
            detail: None,
            metrics: distinct.map(|d| Metrics {
                phase: Some("complete".into()),
                distinct_states: Some(d),
            }),
        }
    }

    fn entry(tlc: StageRecord, warpspec: StageRecord, crash: Option<&str>) -> Entry {
        Entry {
            hash: "ab".into(),
            dirs: vec![],
            tlc: Some(tlc),
            apalache: None,
            warpspec: Some(warpspec),
            warpspec_crash: crash.map(str::to_string),
            file: PathBuf::new(),
        }
    }

    #[test]
    fn classes() {
        let pass = |d| record(Verdict::Pass, Some(d));
        assert_eq!(classify(&entry(pass(5), pass(5), None)), Class::Agree);
        assert_eq!(
            classify(&entry(pass(5), pass(6), None)),
            Class::Disagree(Mismatch::StateCount {
                tlc: 5,
                warpspec: 6
            })
        );
        assert_eq!(
            classify(&entry(
                record(Verdict::Fail, None),
                record(Verdict::Pass, Some(3)),
                None
            )),
            Class::Disagree(Mismatch::Verdict {
                tlc: Verdict::Fail,
                warpspec: Verdict::Pass,
                tlc_says: String::new(),
            })
        );
        // two failures agree only when they are the same kind
        let fail = |code| StageRecord {
            code: Some(code),
            ..record(Verdict::Fail, None)
        };
        assert_eq!(classify(&entry(fail(75), fail(76), None)), Class::Agree);
        assert_eq!(
            classify(&entry(fail(150), fail(75), None)),
            Class::Disagree(Mismatch::Failure {
                tlc: Failure::Rejected,
                warpspec: Failure::Evaluation,
                tlc_says: "150".into(),
            })
        );
        // a refusal next to a TLC pass is still a refusal, never agreement
        let refused = "warpspec exited with status 1\nwarpspec-fuzz: refused unsupported: labels\n";
        assert_eq!(
            classify(&entry(
                pass(5),
                record(Verdict::Crashed, None),
                Some(refused)
            )),
            Class::Refused(Refusal::Unsupported)
        );
        assert_eq!(
            classify(&entry(
                pass(5),
                record(Verdict::Crashed, None),
                Some("warpspec exited with status 137")
            )),
            Class::Fault("no adapter outcome: warpspec exited with status 137".into())
        );
        assert_eq!(
            classify(&entry(record(Verdict::Crashed, None), pass(5), None)),
            Class::TlcInconclusive
        );
    }

    #[test]
    fn encoding_stops_never_agree() {
        let stop = "warpspec exited with status 5\nwarpspec-fuzz: encoding: Encoding overflow\n";
        let crashed = record(Verdict::Crashed, None);
        let tlc_fail = |code| StageRecord {
            code: Some(code),
            ..record(Verdict::Fail, None)
        };
        // TLC's evaluation failed too: plausibly the same error, but unconfirmed
        assert_eq!(
            classify(&entry(tlc_fail(76), crashed.clone(), Some(stop))),
            Class::EncodingUnconfirmed
        );
        // TLC gave a verdict warpspec did not reach
        let m = Mismatch::EncodingStop {
            tlc: Verdict::Pass,
            tlc_says: String::new(),
        };
        assert_eq!(
            classify(&entry(record(Verdict::Pass, Some(2)), crashed, Some(stop))),
            Class::Disagree(m.clone())
        );
        assert_eq!(Class::Disagree(m).triage(), "encoding_stop");
    }

    #[test]
    fn a_false_invariant_settles_only_with_apalache() {
        let tlc = StageRecord {
            code: Some(150),
            detail: Some("The invariant of Inv is equal to FALSE".into()),
            ..record(Verdict::Fail, None)
        };
        let cex = record(Verdict::Counterexample, None);
        let mut e = entry(tlc, cex.clone(), None);
        let m = Mismatch::Verdict {
            tlc: Verdict::Fail,
            warpspec: Verdict::Counterexample,
            tlc_says: "150 The invariant of Inv is equal to FALSE".into(),
        };
        // without a second checker, an empty Init would make warpspec's counterexample wrong
        assert_eq!(classify(&e), Class::Disagree(m.clone()));
        assert_eq!(classify(&e).triage(), "tlc_rejects_false_invariant");
        assert!(classify(&e).is_bug());
        e.apalache = Some(cex);
        assert_eq!(classify(&e), Class::Settled(m));
        assert!(!classify(&e).is_bug());
    }

    #[test]
    fn rejected_false_names_what_recheck_removes() {
        let cfg = "SPECIFICATION Spec\nINVARIANT Inv\nPROPERTY Prop\nCHECK_DEADLOCK FALSE\n";
        let says = |s: &str| Mismatch::Verdict {
            tlc: Verdict::Fail,
            warpspec: Verdict::Counterexample,
            tlc_says: s.into(),
        };
        let inv = says("150 The invariant of Inv is equal to FALSE")
            .rejected_false()
            .unwrap();
        assert_eq!(
            inv.remove_from(cfg),
            "SPECIFICATION Spec\nPROPERTY Prop\nCHECK_DEADLOCK FALSE\n"
        );
        let prop = says("150 The spec is trivially false because FALSE is false.")
            .rejected_false()
            .unwrap();
        assert_eq!(prop, Rejected::Property(None));
        assert_eq!(
            prop.remove_from(cfg),
            "SPECIFICATION Spec\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n"
        );
        assert_eq!(
            says("150 The property of Prop is equal to FALSE").triage(),
            Triage::TlcRejectsFalseProperty
        );
        // a warpspec pass against a FALSE invariant is wrong outright, so nothing to recheck
        let pass = Mismatch::Verdict {
            tlc: Verdict::Fail,
            warpspec: Verdict::Pass,
            tlc_says: "150 The invariant of Inv is equal to FALSE".into(),
        };
        assert_eq!(pass.rejected_false(), None);
        assert_eq!(pass.triage(), Triage::Verdict);
        // TLC's overflow leaves no verdict to check warpspec's pass against
        let int = Mismatch::Verdict {
            tlc: Verdict::Fail,
            warpspec: Verdict::Pass,
            tlc_says: "75 TLC can't handle a number this big.".into(),
        };
        assert_eq!(int.triage(), Triage::TlcIntegerLimit);
        assert!(Class::Disagree(int).is_bug());
    }
}
