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

use color_eyre::eyre::{Context, Result, bail, eyre};
use serde::{Deserialize, Serialize};
use serde_json::json;

use super::Tools;
use super::adapter::{self, Refusal, Tagged};
use super::setup::FUZZTLA_REV;
use crate::util;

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
    /// warpspec ran past the adapter's limit
    Timeout,
    /// TLC crashed or timed out, so there is nothing to compare against
    TlcInconclusive,
    /// warpspec and TLC answer differently: a bug in warpspec or in TLC
    Disagree(Mismatch),
    /// warpspec itself failed: a build failure, a runner crash, unreadable output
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
}

impl Class {
    pub fn label(&self) -> String {
        match self {
            Self::Unchecked => "unchecked".into(),
            Self::Agree => "agree".into(),
            Self::Refused(r) => format!("refused/{}", r.label()),
            Self::Timeout => "timeout".into(),
            Self::TlcInconclusive => "tlc_inconclusive".into(),
            Self::Disagree(_) => "disagree".into(),
            Self::Fault(_) => "fault".into(),
        }
    }

    /// A candidate bug: a disagreement whose warpspec answer is not known right without TLC,
    /// or a failure of warpspec itself
    pub fn is_bug(&self) -> bool {
        match self {
            Self::Disagree(m) => !m.triage().settled(),
            Self::Fault(_) => true,
            _ => false,
        }
    }

    /// The disagreement's triage label, empty for other classes
    pub fn triage(&self) -> &'static str {
        match self {
            Self::Disagree(m) => m.triage().label(),
            _ => "",
        }
    }
}

/// A disagreement's known cause
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Triage {
    /// TLC rejects an invariant that is constantly FALSE (code 150) before the search, and
    /// warpspec reports a counterexample, which every reachable state is
    TlcRejectsFalseInvariant,
    /// TLC rejects a property that is constantly FALSE, so it gives no verdict on the rest
    /// of the spec, and which property warpspec's counterexample names is not recorded
    TlcRejectsFalseProperty,
    /// TLC's 32-bit integers overflowed, so it gives no verdict to compare with
    TlcIntegerLimit,
    /// Both failed, one rejecting the spec where the other's evaluation failed
    FailureKind,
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
            Self::Verdict => "verdict",
            Self::StateCount => "state_count",
        }
    }

    /// warpspec's answer is right without a verdict from TLC, so the entry is no candidate
    /// bug; every other disagreement is one, including those TLC gave no verdict on
    pub fn settled(self) -> bool {
        matches!(self, Self::TlcRejectsFalseInvariant)
    }
}

impl Mismatch {
    /// Sorts a disagreement by its known cause
    pub fn triage(&self) -> Triage {
        match self {
            Self::StateCount { .. } => Triage::StateCount,
            Self::Verdict {
                tlc: Verdict::Fail,
                warpspec: Verdict::Counterexample,
                tlc_says,
            } if rejects_false(tlc_says) == Some(Rejected::Invariant) => {
                Triage::TlcRejectsFalseInvariant
            }
            Self::Verdict {
                tlc: Verdict::Fail,
                warpspec: Verdict::Counterexample,
                tlc_says,
            }
            | Self::Failure {
                tlc: Failure::Rejected,
                warpspec: Failure::Evaluation,
                tlc_says,
            } if rejects_false(tlc_says) == Some(Rejected::Property) => {
                Triage::TlcRejectsFalseProperty
            }
            Self::Failure { .. } => Triage::FailureKind,
            Self::Verdict {
                tlc: Verdict::Fail,
                tlc_says,
                ..
            } if tlc_says.contains("TLC can't handle a number this big") => Triage::TlcIntegerLimit,
            Self::Verdict { .. } => Triage::Verdict,
        }
    }
}

/// What TLC's code 150 says is constantly FALSE
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Rejected {
    Invariant,
    Property,
}

/// Reads TLC's code 150 for a constantly FALSE invariant ("The invariant of Inv is equal to
/// FALSE") or property ("The property of Prop is equal to FALSE", or "The spec is trivially
/// false because FALSE is false." for one TLC reduces to FALSE)
fn rejects_false(tlc_says: &str) -> Option<Rejected> {
    let what = tlc_says.strip_prefix("150 ")?;
    if what.starts_with("The invariant of ") && what.ends_with(" is equal to FALSE") {
        Some(Rejected::Invariant)
    } else if (what.starts_with("The property of ") && what.ends_with(" is equal to FALSE"))
        || what == "The spec is trivially false because FALSE is false."
    {
        Some(Rejected::Property)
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
        }
    }
}

/// Compares warpspec's record of an entry with TLC's
pub fn classify(e: &Entry) -> Class {
    let Some(w) = &e.warpspec else {
        return Class::Unchecked;
    };
    if w.verdict == Verdict::Crashed {
        let diagnostic = e.warpspec_crash.as_deref().unwrap_or("");
        return match adapter::parse_tag(diagnostic) {
            Some(Tagged::Refused(r, _)) => Class::Refused(r),
            Some(Tagged::Timeout) => Class::Timeout,
            Some(Tagged::Fault(m)) => Class::Fault(m),
            // FuzzTLA's own limit, or the memory scope, stopped the adapter
            None if diagnostic.contains("timed out") => Class::Timeout,
            None => Class::Fault(format!(
                "no adapter outcome: {}",
                diagnostic.lines().next().unwrap_or("no diagnostic")
            )),
        };
    }
    let Some(t) = e.tlc.as_ref().filter(|t| t.verdict != Verdict::Crashed) else {
        return Class::TlcInconclusive;
    };
    if t.verdict != w.verdict {
        return Class::Disagree(Mismatch::Verdict {
            tlc: t.verdict,
            warpspec: w.verdict,
            tlc_says: t.says(),
        });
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

/// The module and cfg warpspec checked for `entry`: the module without the Apalache modules,
/// which a generic checker without them gets, and the cfg FuzzTLA writes for TLC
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
    let module = without_apalache(&printed.stdout);
    fs::create_dir_all(out)?;
    fs::write(out.join("FuzzInput.tla"), &module)?;
    fs::write(out.join("FuzzInput.cfg"), tlc_cfg(&module))?;
    Ok(())
}

/// The module with `Apalache` and `Variants` dropped from EXTENDS, as FuzzTLA renders it for
/// a generic checker that reads neither
pub fn without_apalache(module: &str) -> String {
    module
        .lines()
        .map(|l| match l.strip_prefix("EXTENDS ") {
            Some(list) => {
                let kept: Vec<&str> = list
                    .split(',')
                    .map(str::trim)
                    .filter(|m| !matches!(*m, "Apalache" | "Variants"))
                    .collect();
                format!("EXTENDS {}", kept.join(", "))
            }
            None => l.to_string(),
        })
        .collect::<Vec<_>>()
        .join("\n")
        + "\n"
}

/// TLC's cfg for a pbt module: the specification and invariant, and the property when the
/// module has one (FuzzTLA writes `Prop == TRUE` for a module without one)
pub fn tlc_cfg(module: &str) -> String {
    let mut cfg = String::from("SPECIFICATION Spec\nINVARIANT Inv\n");
    let mut lines = module.lines().skip_while(|l| !l.starts_with("Prop =="));
    let body: String = lines
        .next()
        .map(|first| {
            std::iter::once(first.trim_start_matches("Prop ==").to_string())
                .chain(
                    lines
                        .take_while(|l| l.starts_with(char::is_whitespace) || l.is_empty())
                        .map(str::to_string),
                )
                .collect::<Vec<_>>()
                .join(" ")
        })
        .unwrap_or_default();
    let body = body.split("(*").next().unwrap_or("").trim().to_string();
    if !body.is_empty() && body != "TRUE" {
        cfg.push_str("PROPERTY Prop\n");
    }
    cfg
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
    pub timeout: usize,
    pub tlc_inconclusive: usize,
    pub disagree: usize,
    /// Disagreements by [`Mismatch::triage`]
    pub disagree_by_triage: BTreeMap<String, usize>,
    /// Disagreements not explained by TLC's behaviour, plus faults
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
            "{} entries, {} checked: {} agree, {} refused {:?}, {} disagree {:?}, {} fault, {} timeout, {} TLC inconclusive, {} unchecked; {} candidate bugs",
            self.entries,
            self.checked,
            self.agree,
            refused,
            self.refused,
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
            Class::Disagree(m) => m.to_string(),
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
        fs::remove_dir_all(&bugs_dir)
            .wrap_err_with(|| format!("clear {}", bugs_dir.display()))?;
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
    fn only_settled_disagreements_leave_the_candidate_bugs() {
        let disagree = |tlc, warpspec, says: &str| {
            Class::Disagree(Mismatch::Verdict {
                tlc,
                warpspec,
                tlc_says: says.into(),
            })
        };
        // every reachable state violates a FALSE invariant, so any counterexample is right
        let invariant = disagree(
            Verdict::Fail,
            Verdict::Counterexample,
            "150 The invariant of Inv is equal to FALSE",
        );
        assert_eq!(invariant.triage(), "tlc_rejects_false_invariant");
        assert!(!invariant.is_bug());
        // a FALSE property leaves TLC no verdict on Inv, which warpspec may have got wrong
        for says in [
            "150 The property of Prop is equal to FALSE",
            "150 The spec is trivially false because FALSE is false.",
        ] {
            let property = disagree(Verdict::Fail, Verdict::Counterexample, says);
            assert_eq!(property.triage(), "tlc_rejects_false_property");
            assert!(property.is_bug());
        }
        let first = Class::Disagree(Mismatch::Failure {
            tlc: Failure::Rejected,
            warpspec: Failure::Evaluation,
            tlc_says: "150 The property of Prop is equal to FALSE".into(),
        });
        assert_eq!(first.triage(), "tlc_rejects_false_property");
        assert!(first.is_bug());
        // a FALSE invariant against a warpspec pass is wrong
        let pass = disagree(
            Verdict::Fail,
            Verdict::Pass,
            "150 The invariant of Inv is equal to FALSE",
        );
        assert_eq!(pass.triage(), "verdict");
        assert!(pass.is_bug());
        // TLC's overflow leaves no verdict to check warpspec's pass against
        let int = disagree(
            Verdict::Fail,
            Verdict::Pass,
            "75 TLC can't handle a number this big.",
        );
        assert_eq!(int.triage(), "tlc_integer_limit");
        assert!(int.is_bug());
    }

    #[test]
    fn cfg_names_a_property_only_when_there_is_one() {
        let none = "Inv == TRUE\nProp == TRUE\n\n(*\n  @type: x;\n*)\nLiveness == TRUE\n";
        assert_eq!(tlc_cfg(none), "SPECIFICATION Spec\nINVARIANT Inv\n");
        let some = "Prop ==\n  [](<>(x > 1))\n\nLiveness == Prop\n";
        assert_eq!(
            tlc_cfg(some),
            "SPECIFICATION Spec\nINVARIANT Inv\nPROPERTY Prop\n"
        );
        assert_eq!(
            without_apalache("EXTENDS Integers, TLC, Apalache, Variants\nX == 1"),
            "EXTENDS Integers, TLC\nX == 1\n"
        );
    }
}
