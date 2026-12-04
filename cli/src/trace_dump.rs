//! A counterexample as TLC's `-dumpTrace json` and `-dumpTrace tla` write it, and the trace
//! TLC's `-difftrace` prints
//!
//! Both dumps hold the trace's states, each numbered and given as a record of its variables,
//! and its steps, each a state, the action taken with where the spec defines it, and the next
//! state. A lasso's closing step back to an earlier state is a step too; one that closes by
//! stuttering is not, as in TLC. The JSON file is `{"counterexample": {"action": [...],
//! "state": [...]}, "vars": [...]}`, with each value converted as TLC's `Json` module converts
//! it: sets and sequences as arrays, records as objects, other functions as objects keyed by
//! their arguments as TLC prints them. The TLA+ file is a module named after the file that
//! defines `CounterExample` as the same record. A state's variables are listed in the order the
//! spec declares them, as warpspec prints a trace; TLC lists them in the order of SANY's symbol
//! table, which can differ.
//!
//! TLC writes a dump for an invariant or property violation and for a deadlock, not for an
//! error evaluating the spec, nor under `-continue` or `-dfid`

use std::collections::HashMap;
use std::fmt::Write as _;
use std::path::{Path, PathBuf};

use serde::Serialize;
use serde_json::{Map, Value, json};
use warpspec_syntax::Range;
use warpspec_syntax::ast::{DefKind, Expr, ExprKind, Module, Unit};

use crate::outcome::Verdict;
use crate::report::Draft;

/// A counterexample file format of TLC's `-dumpTrace`
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "lowercase")]
pub enum TraceFormat {
    Json,
    Tla,
}

impl TraceFormat {
    /// The format TLC's `-dumpTrace` names `name`, in any case as TLC reads it, among those
    /// warpspec writes
    pub fn parse(name: &str) -> Option<Self> {
        match name.to_ascii_lowercase().as_str() {
            "json" => Some(Self::Json),
            "tla" => Some(Self::Tla),
            _ => None,
        }
    }
}

/// How a TLA+ counterexample file names its module
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ModuleName {
    /// The path as given without its first `.tla`, as CommunityModules'
    /// `_TLAPlusCounterExample` names it for TLC, even when that is no module name
    AsTlc,
    /// The file's name without its extension, so the file parses as a module
    Stem,
}

/// A counterexample file to write
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TraceDump {
    pub format: TraceFormat,
    /// As given, relative to the working directory as in TLC
    pub path: PathBuf,
    pub module: ModuleName,
}

/// A counterexample file the check wrote, or why it could not
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct Written {
    pub format: TraceFormat,
    pub path: PathBuf,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub error: Option<String>,
}

/// How a check prints and saves its counterexample: TLC's `-difftrace` and `-dumpTrace`
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct TraceOutput {
    /// Print each state after the first with only the variables that changed
    pub diff: bool,
    pub dumps: Vec<TraceDump>,
}

impl TraceOutput {
    /// Applies these to a finished check: writes the dumps of its counterexample, reading
    /// the spec's modules from `libs`, and diffs the traces it prints; a `simulated` trace
    /// diffs its last state too, as TLC's simulator prints it
    pub fn apply(
        &self,
        libs: &[PathBuf],
        simulated: bool,
        draft: &mut Draft,
        verdict: &mut Verdict,
    ) {
        if !self.dumps.is_empty()
            && let Some(trace) = counterexample(draft, verdict)
            && let Some(spec) = &draft.spec
        {
            let info = SpecInfo::load(spec, libs);
            draft.trace_dumps = write_all(&trace, &info, &self.dumps);
        }
        if self.diff {
            if let Some(t) = &mut draft.trace_text {
                *t = diff_trace(t, !simulated);
            }
            if let Verdict::Violations { found, .. } = verdict {
                for f in found.all_mut() {
                    if let Some(t) = &mut f.trace_text {
                        *t = diff_trace(t, !simulated);
                    }
                }
            }
        }
    }
}

/// The counterexample TLC would dump for `verdict`: a violation's or a deadlock's, not an
/// evaluation error's, nor any of a `--continue` search, which TLC writes no file for
fn counterexample(draft: &Draft, verdict: &Verdict) -> Option<Trace> {
    match verdict {
        Verdict::LivenessViolated { .. } => draft.lasso_trace.as_ref().and_then(Trace::lasso),
        Verdict::Violated { .. } | Verdict::Deadlock | Verdict::PropertyViolated { .. } => {
            match &draft.lasso_trace {
                Some(l) => Trace::lasso(l),
                None => draft.trace.as_ref().and_then(Trace::safety),
            }
        }
        _ => None,
    }
}

/// One state of a trace: its number and each variable with its value as TLC prints it, in
/// the order the spec declares them
#[derive(Clone, Debug, PartialEq)]
struct State {
    n: u64,
    vars: Vec<(String, String)>,
}

/// One step of a trace, between two of its states by index
#[derive(Clone, Debug, PartialEq)]
struct Step {
    from: usize,
    action: String,
    to: usize,
}

/// A counterexample's states and steps
#[derive(Clone, Debug, PartialEq)]
pub struct Trace {
    states: Vec<State>,
    steps: Vec<Step>,
}

impl Trace {
    /// A safety counterexample from the report's `trace`: its states, each stepped to from
    /// the one before by its `action`
    pub fn safety(v: &Value) -> Option<Self> {
        let states: Vec<(State, String)> =
            v.as_array()?.iter().map(state).collect::<Option<_>>()?;
        let steps = (1..states.len())
            .map(|i| Step {
                from: i - 1,
                action: states[i].1.clone(),
                to: i,
            })
            .collect();
        Some(Self {
            states: states.into_iter().map(|(s, _)| s).collect(),
            steps,
        })
    }

    /// A liveness counterexample from the report's `lasso_trace`: its stem and cycle, and the
    /// step back into the cycle unless it closes by stuttering
    pub fn lasso(v: &Value) -> Option<Self> {
        let list = |k: &str| v.get(k)?.as_array().cloned();
        let all: Vec<Value> = list("stem")?.into_iter().chain(list("cycle")?).collect();
        let mut trace = Self::safety(&Value::Array(all))?;
        let back = v.get("back_to")?;
        let action = back.get("action")?.as_str()?;
        if action != "Stuttering" {
            let n = back.get("state")?.as_u64()?;
            let to = trace.states.iter().position(|s| s.n == n)?;
            trace.steps.push(Step {
                from: trace.states.len() - 1,
                action: action.to_string(),
                to,
            });
        }
        Some(trace)
    }
}

/// A trace state's number, variables and the action that reached it
fn state(v: &Value) -> Option<(State, String)> {
    let vars = v
        .get("tla")?
        .as_object()?
        .iter()
        .map(|(k, v)| Some((k.clone(), v.as_str()?.to_string())))
        .collect::<Option<_>>()?;
    let s = State {
        n: v.get("state")?.as_u64()?,
        vars,
    };
    let action = v.get("action").and_then(Value::as_str).unwrap_or_default();
    Some((s, action.to_string()))
}

/// Where the spec defines an action: its body, as TLC locates a step's action
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Location {
    pub range: Range,
    pub module: String,
}

/// Where the spec defines each operator, which the dumps and TLC's coverage name
#[derive(Clone, Debug, Default)]
pub struct SpecInfo {
    /// Each top-level definition by name, its name's place and its body's, as the root module
    /// and the modules it extends define it, the root's first
    defs: HashMap<String, (Location, Location)>,
    /// Each top-level definition's first conjunct that is a bare name, which for a
    /// specification `Init /\ [][Next]_v` names its initial predicate
    first_names: HashMap<String, String>,
}

impl SpecInfo {
    /// The definitions of the spec at `spec` and of the modules it extends found beside it or
    /// in `libs`
    pub fn load(spec: &Path, libs: &[PathBuf]) -> Self {
        let mut info = Self::default();
        let dir = spec.parent().unwrap_or(Path::new("."));
        let mut queue = vec![spec.to_path_buf()];
        let mut seen = Vec::new();
        while let Some(path) = queue.pop() {
            if seen.contains(&path) {
                continue;
            }
            seen.push(path.clone());
            let Some(module) = parse_module(&path) else {
                continue;
            };
            for e in &module.extends {
                let file = format!("{}.tla", e.name);
                if let Some(found) = std::iter::once(dir)
                    .chain(libs.iter().map(PathBuf::as_path))
                    .map(|d| d.join(&file))
                    .find(|p| p.is_file())
                {
                    queue.insert(0, found);
                }
            }
            info.add(&module);
        }
        info
    }

    /// The definitions of `module`, behind those already found
    fn add(&mut self, module: &Module) {
        for unit in &module.units {
            let Unit::Def(def) = unit else { continue };
            let body = match &def.kind {
                DefKind::Op { body, .. } | DefKind::Fcn { body, .. } => body,
                DefKind::Instance { .. } => continue,
            };
            let at = |range| Location {
                range,
                module: module.name.name.to_string(),
            };
            let name = def.name.name.to_string();
            if !self.defs.contains_key(&name)
                && let Some(first) = first_name(body)
            {
                self.first_names.insert(name.clone(), first);
            }
            self.defs
                .entry(name)
                .or_insert((at(def.name.range), at(body.range)));
        }
    }

    /// Where `action` is defined: its name and its body
    pub fn definition(&self, action: &str) -> Option<&(Location, Location)> {
        self.defs.get(action)
    }

    /// The initial predicate of the specification `spec` defines, when its first conjunct
    /// names one, as TLC names it in its coverage
    pub fn initial_predicate(&self, spec: &str) -> Option<&str> {
        self.first_names.get(spec).map(String::as_str)
    }
}

/// The first conjunct of `e` that is a bare name
fn first_name(e: &Expr) -> Option<String> {
    match &e.kind {
        ExprKind::Paren(inner) => first_name(inner),
        ExprKind::Conj(items) => items.first().and_then(first_name),
        ExprKind::Infix(op, left, _) if &*op.name == "\\land" => first_name(left),
        ExprKind::Name(id) => id.simple().map(|i| i.name.to_string()),
        _ => None,
    }
}

/// The module in the file at `path`, when it reads and parses
fn parse_module(path: &Path) -> Option<Module> {
    let src = std::fs::read_to_string(path).ok()?;
    let stem = path.file_stem()?.to_string_lossy();
    warpspec_syntax::parse(&stem, &src).ok()
}

/// `trace` in `format`, as TLC writes the file at `path`
pub fn render(trace: &Trace, info: &SpecInfo, dump: &TraceDump) -> Result<String, String> {
    match dump.format {
        TraceFormat::Json => to_json(trace, info).map(|v| v.to_string()),
        TraceFormat::Tla => {
            let module = match dump.module {
                ModuleName::AsTlc => dump.path.to_string_lossy().replacen(".tla", "", 1),
                ModuleName::Stem => dump
                    .path
                    .file_stem()
                    .map_or_else(String::new, |s| s.to_string_lossy().into_owned()),
            };
            Ok(format!(
                "---- MODULE {module} ----\nLOCAL INSTANCE TLC\n\nCounterExample == \n\t{}\n\n====",
                to_tla(trace, info)
            ))
        }
    }
}

/// Writes each of `dumps` for `trace`, saying what became of each
pub fn write_all(trace: &Trace, info: &SpecInfo, dumps: &[TraceDump]) -> Vec<Written> {
    dumps
        .iter()
        .map(|d| {
            let error = render(trace, info, d)
                .and_then(|text| {
                    // TLC creates the directories the path names
                    let dirs = match d.path.parent() {
                        Some(dir) if !dir.as_os_str().is_empty() => std::fs::create_dir_all(dir),
                        _ => Ok(()),
                    };
                    dirs.and_then(|()| std::fs::write(&d.path, text))
                        .map_err(|e| format!("cannot write {}: {e}", d.path.display()))
                })
                .err();
            Written {
                format: d.format,
                path: d.path.clone(),
                error,
            }
        })
        .collect()
}

fn to_json(trace: &Trace, info: &SpecInfo) -> Result<Value, String> {
    let record = |s: &State| -> Result<Value, String> {
        let mut out = Map::new();
        for (name, text) in &s.vars {
            out.insert(name.clone(), tlc_json(&parse_value(text)?));
        }
        Ok(Value::Object(out))
    };
    let numbered = |i: usize| -> Result<Value, String> {
        let s = &trace.states[i];
        Ok(json!([s.n, record(s)?]))
    };
    let states = (0..trace.states.len())
        .map(numbered)
        .collect::<Result<Vec<_>, _>>()?;
    let actions = trace
        .steps
        .iter()
        .map(|st| {
            let mut a = Map::new();
            a.insert("name".into(), json!(st.action));
            if let Some((_, loc)) = info.definition(&st.action) {
                let r = &loc.range;
                a.insert(
                    "location".into(),
                    json!({"beginLine": r.begin_line, "beginColumn": r.begin_col, "endLine": r.end_line, "endColumn": r.end_col, "module": loc.module}),
                );
            }
            Ok(json!([numbered(st.from)?, a, numbered(st.to)?]))
        })
        .collect::<Result<Vec<_>, String>>()?;
    let vars: Vec<&str> = trace
        .states
        .first()
        .map(|s| s.vars.iter().map(|(n, _)| n.as_str()).collect())
        .unwrap_or_default();
    Ok(json!({"counterexample": {"action": actions, "state": states}, "vars": vars}))
}

fn to_tla(trace: &Trace, info: &SpecInfo) -> String {
    let numbered = |i: usize| {
        let s = &trace.states[i];
        let fields: Vec<String> = s
            .vars
            .iter()
            .map(|(name, text)| format!("{name} |-> {}", one_line(text)))
            .collect();
        format!("<<{}, [{}]>>", s.n, fields.join(", "))
    };
    let actions: Vec<String> = trace
        .steps
        .iter()
        .map(|st| {
            let mut a = format!("[name |-> {}", tla_string(&st.action));
            if let Some((_, loc)) = info.definition(&st.action) {
                let r = &loc.range;
                let _ = write!(
                    a,
                    ", location |-> [beginLine |-> {}, beginColumn |-> {}, endLine |-> {}, endColumn |-> {}, module |-> {}]",
                    r.begin_line,
                    r.begin_col,
                    r.end_line,
                    r.end_col,
                    tla_string(&loc.module)
                );
            }
            a.push(']');
            format!("<<{}, {a}, {}>>", numbered(st.from), numbered(st.to))
        })
        .collect();
    let states: Vec<String> = (0..trace.states.len()).map(numbered).collect();
    format!(
        "[action |-> {{{}}}, state |-> {{{}}}]",
        actions.join(", "),
        states.join(", ")
    )
}

/// A value TLC printed across lines, as it prints it on one
fn one_line(text: &str) -> String {
    text.lines().map(str::trim).collect::<Vec<_>>().join(" ")
}

/// `s` as a TLA+ string literal, as TLC prints it
fn tla_string(s: &str) -> String {
    let mut out = String::from('"');
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\t' => out.push_str("\\t"),
            '\r' => out.push_str("\\r"),
            '\u{c}' => out.push_str("\\f"),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

/// A value as TLC prints it, read back
#[derive(Clone, Debug, PartialEq)]
enum Tv {
    Int(i64),
    Bool(bool),
    Str(String),
    Model(String),
    Set(Vec<Tv>),
    Seq(Vec<Tv>),
    Rec(Vec<(String, Tv)>),
    /// Each argument as TLC prints it, the argument and the value
    Fun(Vec<(String, Tv, Tv)>),
}

/// The value as TLC's `Json` module converts it
fn tlc_json(v: &Tv) -> Value {
    match v {
        Tv::Int(i) => json!(i),
        Tv::Bool(b) => json!(b),
        Tv::Str(s) | Tv::Model(s) => json!(s),
        Tv::Set(xs) | Tv::Seq(xs) => Value::Array(xs.iter().map(tlc_json).collect()),
        Tv::Rec(fs) => Value::Object(fs.iter().map(|(k, v)| (k.clone(), tlc_json(v))).collect()),
        Tv::Fun(kv) => Value::Object(
            kv.iter()
                .map(|(text, k, v)| {
                    let key = match k {
                        Tv::Str(s) => s.clone(),
                        _ => text.clone(),
                    };
                    (key, tlc_json(v))
                })
                .collect(),
        ),
    }
}

/// Reads `text`, a value as TLC prints it
fn parse_value(text: &str) -> Result<Tv, String> {
    let mut p = ValueParser {
        s: text.as_bytes(),
        text,
        i: 0,
    };
    let v = p.value()?;
    p.ws();
    match p.i == p.s.len() {
        true => Ok(v),
        false => Err(p.fail("the end of the value")),
    }
}

struct ValueParser<'a> {
    s: &'a [u8],
    text: &'a str,
    i: usize,
}

impl ValueParser<'_> {
    fn fail(&self, wanted: &str) -> String {
        format!(
            "cannot convert the value {} to JSON: expected {wanted} at column {}",
            self.text,
            self.i + 1
        )
    }

    fn ws(&mut self) {
        while self.s.get(self.i).is_some_and(u8::is_ascii_whitespace) {
            self.i += 1;
        }
    }

    fn eat(&mut self, tok: &str) -> bool {
        self.ws();
        if self.s[self.i..].starts_with(tok.as_bytes()) {
            self.i += tok.len();
            true
        } else {
            false
        }
    }

    fn expect(&mut self, tok: &str) -> Result<(), String> {
        match self.eat(tok) {
            true => Ok(()),
            false => Err(self.fail(&format!("`{tok}`"))),
        }
    }

    /// Values separated by commas up to `close`
    fn list(&mut self, close: &str) -> Result<Vec<Tv>, String> {
        let mut out = Vec::new();
        if self.eat(close) {
            return Ok(out);
        }
        loop {
            out.push(self.value()?);
            if self.eat(close) {
                return Ok(out);
            }
            self.expect(",")?;
        }
    }

    fn word(&mut self) -> &str {
        let start = self.i;
        while self
            .s
            .get(self.i)
            .is_some_and(|c| c.is_ascii_alphanumeric() || *c == b'_')
        {
            self.i += 1;
        }
        &self.text[start..self.i]
    }

    fn int(&mut self) -> Result<i64, String> {
        self.ws();
        let neg = self.eat("-");
        let digits = self.word();
        let n: i64 = digits.parse().map_err(|_| self.fail("an integer"))?;
        Ok(if neg { -n } else { n })
    }

    fn value(&mut self) -> Result<Tv, String> {
        self.ws();
        let Some(&c) = self.s.get(self.i) else {
            return Err(self.fail("a value"));
        };
        if self.eat("<<") {
            return self.list(">>").map(Tv::Seq);
        }
        if self.eat("{") {
            return self.list("}").map(Tv::Set);
        }
        if self.eat("[") {
            let mut fields = Vec::new();
            loop {
                self.ws();
                let name = self.word().to_string();
                if name.is_empty() {
                    return Err(self.fail("a field name"));
                }
                self.expect("|->")?;
                fields.push((name, self.value()?));
                if self.eat("]") {
                    return Ok(Tv::Rec(fields));
                }
                self.expect(",")?;
            }
        }
        if self.eat("(") {
            let mut pairs = Vec::new();
            loop {
                self.ws();
                let start = self.i;
                let k = self.value()?;
                let text = one_line(&self.text[start..self.i]);
                self.expect(":>")?;
                pairs.push((text, k, self.value()?));
                if self.eat(")") {
                    return Ok(Tv::Fun(pairs));
                }
                self.expect("@@")?;
            }
        }
        if c == b'"' {
            self.i += 1;
            let mut out = String::new();
            let mut chars = self.text[self.i..].char_indices();
            while let Some((k, ch)) = chars.next() {
                match ch {
                    '"' => {
                        self.i += k + 1;
                        return Ok(Tv::Str(out));
                    }
                    '\\' => match chars.next().map(|(_, e)| e) {
                        Some('n') => out.push('\n'),
                        Some('t') => out.push('\t'),
                        Some('r') => out.push('\r'),
                        Some('f') => out.push('\u{c}'),
                        Some(e) => out.push(e),
                        None => break,
                    },
                    ch => out.push(ch),
                }
            }
            return Err(self.fail("the end of the string"));
        }
        // a model value such as `4B` starts with a digit too
        let numeral = |s: &str| !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit());
        let at = self.i;
        if c.is_ascii_digit() && !numeral(self.word()) {
            self.i = at;
            return Ok(Tv::Model(self.word().to_string()));
        }
        self.i = at;
        if c == b'-' || c.is_ascii_digit() {
            let lo = self.int()?;
            if self.eat("..") {
                let hi = self.int()?;
                return Ok(Tv::Set((lo..=hi).map(Tv::Int).collect()));
            }
            return Ok(Tv::Int(lo));
        }
        let w = self.word().to_string();
        match w.as_str() {
            "" => Err(self.fail("a value")),
            "TRUE" => Ok(Tv::Bool(true)),
            "FALSE" => Ok(Tv::Bool(false)),
            _ => Ok(Tv::Model(w)),
        }
    }
}

/// One state of a printed trace: its header line, the line after its variables, and each
/// variable's name and lines
struct StateBlock {
    header: usize,
    end: usize,
    vars: Vec<(String, String)>,
}

/// The TLC-format trace `text` as TLC's `-difftrace` prints it: the first state whole, each
/// later state only with the variables whose values differ from the state before, except
/// that with `whole_last` a trace that ends at a failing state, not a lasso, prints its last
/// state whole, as TLC's model checker does and its simulator does not
pub fn diff_trace(text: &str, whole_last: bool) -> String {
    let lasso = text.lines().any(|l| {
        l.starts_with("Back to state ") || (l.starts_with("State ") && l.ends_with(": Stuttering"))
    });
    let lines: Vec<&str> = text.lines().collect();
    let mut blocks: Vec<StateBlock> = Vec::new();
    let mut i = 0;
    while i < lines.len() {
        let l = lines[i];
        let is_state = l.starts_with("State ") && l.contains(": ") && !l.ends_with(": Stuttering");
        if !is_state {
            i += 1;
            continue;
        }
        let start = i;
        i += 1;
        let mut chunks: Vec<(String, String)> = Vec::new();
        while i < lines.len() && !lines[i].trim().is_empty() {
            let line = lines[i];
            match line.strip_prefix("/\\ ") {
                Some(rest) => chunks.push((var_name(rest), line.to_string())),
                None if chunks.is_empty() => chunks.push((var_name(line), line.to_string())),
                None => {
                    let last = chunks.last_mut().expect("a chunk");
                    last.1.push('\n');
                    last.1.push_str(line);
                }
            }
            i += 1;
        }
        blocks.push(StateBlock {
            header: start,
            end: i,
            vars: chunks,
        });
    }
    let Some(last) = blocks.len().checked_sub(1) else {
        return text.to_string();
    };
    let mut out: Vec<String> = Vec::new();
    let mut next = 0;
    for (b, block) in blocks.iter().enumerate() {
        out.extend(lines[next..block.header].iter().map(|l| l.to_string()));
        out.push(lines[block.header].to_string());
        let whole = b == 0 || (b == last && whole_last && !lasso);
        for (name, chunk) in &block.vars {
            let same = !whole
                && blocks[b - 1]
                    .vars
                    .iter()
                    .any(|(n, c)| n == name && c == chunk);
            if !same {
                out.push(chunk.clone());
            }
        }
        next = block.end;
    }
    out.extend(lines[next..].iter().map(|l| l.to_string()));
    let mut joined = out.join("\n");
    if text.ends_with('\n') {
        joined.push('\n');
    }
    joined
}

/// The variable a state's line `x = v` gives
fn var_name(line: &str) -> String {
    line.split_once(" = ")
        .map_or(line, |(n, _)| n)
        .trim()
        .to_string()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reads_values_as_tlc_prints_them_into_tlcs_json() {
        let cases = [
            ("0", json!(0)),
            ("-3", json!(-3)),
            ("\"x\\\"y\"", json!("x\"y")),
            ("TRUE", json!(true)),
            ("M", json!("M")),
            ("{}", json!([])),
            ("<<>>", json!([])),
            ("{{}, 1..3}", json!([[], [1, 2, 3]])),
            (
                "[p |-> 1, q |-> <<TRUE, \"a\">>]",
                json!({"p": 1, "q": [true, "a"]}),
            ),
            ("(1 :> 1 @@ 3 :> 3)", json!({"1": 1, "3": 3})),
            ("(<<1, 2>> :> -1)", json!({"<<1, 2>>": -1})),
            ("(\"a\" :> 1 @@ M :> 2)", json!({"a": 1, "M": 2})),
            ("[a |-> 1,\n   b |-> 2]", json!({"a": 1, "b": 2})),
        ];
        for (text, want) in cases {
            let got = parse_value(text).map(|v| tlc_json(&v));
            assert_eq!(got, Ok(want), "{text}");
        }
        assert_eq!(
            parse_value("{4B, 12}").map(|v| tlc_json(&v)),
            Ok(json!(["4B", 12]))
        );
        assert!(parse_value("[S -> T]").is_err());
        assert!(parse_value("1 2").is_err());
    }

    #[test]
    fn diffs_a_trace_as_tlc_difftrace_does() {
        let safety = "Error: Invariant Inv is violated.\nError: The behavior up to this point is:\nState 1: <Initial predicate>\n/\\ a = 0\n/\\ b = {M}\n\nState 2: <Step>\n/\\ a = 1\n/\\ b = {M}\n\nState 3: <Step>\n/\\ a = 2\n/\\ b = {M}";
        assert_eq!(
            diff_trace(safety, true),
            "Error: Invariant Inv is violated.\nError: The behavior up to this point is:\nState 1: <Initial predicate>\n/\\ a = 0\n/\\ b = {M}\n\nState 2: <Step>\n/\\ a = 1\n\nState 3: <Step>\n/\\ a = 2\n/\\ b = {M}"
        );
        // TLC's simulator diffs the failing state too
        assert!(diff_trace(safety, false).ends_with("State 3: <Step>\n/\\ a = 2"));
        // a lasso diffs its last state too, and a value across lines is one variable
        let lasso = "State 1: <Initial predicate>\n/\\ a = 0\n/\\ w = [p |->\n      1]\n\nState 2: <Step>\n/\\ a = 1\n/\\ w = [p |->\n      1]\n\nBack to state 1: <Back>\n";
        assert_eq!(
            diff_trace(lasso, true),
            "State 1: <Initial predicate>\n/\\ a = 0\n/\\ w = [p |->\n      1]\n\nState 2: <Step>\n/\\ a = 1\n\nBack to state 1: <Back>\n"
        );
    }

    #[test]
    fn reads_a_lasso_with_its_closing_step() {
        let v = json!({
            "stem": [{"state": 1, "tla": {"a": "0"}, "action": "Initial predicate"}],
            "cycle": [
                {"state": 2, "tla": {"a": "1"}, "action": "Step"},
                {"state": 3, "tla": {"a": "2"}, "action": "Step"}
            ],
            "back_to": {"state": 2, "action": "Back"}
        });
        let t = Trace::lasso(&v).expect("a lasso");
        assert_eq!(t.states.len(), 3);
        assert_eq!(
            t.steps.last(),
            Some(&Step {
                from: 2,
                action: "Back".into(),
                to: 1
            })
        );
        let info = SpecInfo::default();
        assert_eq!(
            to_tla(&t, &info),
            "[action |-> {<<<<1, [a |-> 0]>>, [name |-> \"Step\"], <<2, [a |-> 1]>>>>, <<<<2, [a |-> 1]>>, [name |-> \"Step\"], <<3, [a |-> 2]>>>>, <<<<3, [a |-> 2]>>, [name |-> \"Back\"], <<2, [a |-> 1]>>>>}, state |-> {<<1, [a |-> 0]>>, <<2, [a |-> 1]>>, <<3, [a |-> 2]>>}]"
        );
        let stutter = json!({"stem": [], "cycle": [{"state": 1, "tla": {"a": "0"}, "action": "Initial predicate"}], "back_to": {"state": 1, "action": "Stuttering"}});
        assert!(Trace::lasso(&stutter).expect("a lasso").steps.is_empty());
    }
}
