//! Loading a spec and its cfg into a [`Program`]: SANY's checks, each loaded module lowered,
//! its INSTANCEs expanded, every definition in one namespace and compiled, and the cfg's
//! constants, behavior and checks bound
//!
//! Anything the interpreter does not evaluate as TLC does is refused with
//! [`Fault::Unsupported`] rather than guessed: a spec SANY rejects, a cfg it cannot read or
//! that names what the spec does not define, a parameterized or unexpandable INSTANCE that is
//! used, two definitions of one name that mean different things, scoped and point overrides,
//! and the operators TLC computes in Java. A PROPERTY's temporal conjuncts and the
//! SPECIFICATION's fairness are kept as written for the liveness pass (`live.rs`), which
//! refuses what it does not check as TLC does

use std::cell::RefCell;
use std::collections::{HashMap, HashSet};
use std::ops::Range;
use std::path::{Path, PathBuf};
use std::rc::Rc;

use warpspec_syntax::cfg::{self, Config, Constant};
use warpspec_syntax::lower::{self, Ast, Decl, Def, Module};
use warpspec_syntax::{Library, SearchDir, check_file};

use crate::bundled;
use crate::check::Stop;
use crate::compile::{Compiler, Globals};
use crate::error::{Fault, R};
use crate::eval::{Binding, Closure, Env, lookup};
use crate::ir::{Bi, Expr, OpDef, OpId, PathEl, Slot};
use crate::java::{EffectPolicy, Java, Reach};
use crate::value::{Atom, Interner, Value};

/// Modules TLC builds in, whose operators are evaluated natively and never read from source
const STANDARD: &[&str] = &[
    "Naturals",
    "Integers",
    "Sequences",
    "FiniteSets",
    "TLC",
    "TLAPS",
    "NaturalsInduction",
    "WellFoundedInduction",
    "FiniteSetTheorems",
    "SequenceTheorems",
    "SequencesExtTheorems",
    "FunctionTheorems",
    "Reals",
];

/// Operators TLC overrides in Java whose definitions mean something else for some arguments
/// or cannot be evaluated, by module
const JAVA_DIFFERS: &[(&str, &str)] = &[
    ("Graphs", "AreConnectedIn"),
    ("Bitwise", "^^"),
    ("Bitwise", "&"),
    ("Bitwise", "|"),
    ("Bitwise", "shiftR"),
    ("Bitwise", "Not"),
    ("SequencesExt", "LongestCommonPrefix"),
    ("DyadicRationals", "Reduce"),
];

/// A spec and its cfg, ready to check
pub struct Program {
    pub(crate) interner: Interner,
    /// The state variables, in TLC's order
    pub(crate) vars: Vec<String>,
    pub(crate) ops: Vec<OpDef>,
    /// The initial predicate
    pub(crate) init: Expr,
    /// The next-state action
    pub(crate) next: Expr,
    /// The cfg's INVARIANTs, then each `[]P` of a PROPERTY, with the name a violation reports
    pub(crate) invariants: Vec<(String, Expr)>,
    /// The cfg's INVARIANTs, then its PROPERTYs, that are constant definitions TLC computes
    /// at startup, which fail the cfg when the value computed is FALSE
    pub(crate) constant_checks: Vec<ConstantCheck>,
    /// Each state predicate a PROPERTY conjoins outside `[]`, which TLC checks on the initial
    /// states, with the PROPERTY's name
    pub(crate) init_props: Vec<(String, Expr)>,
    /// Each `[][A]_v` of a PROPERTY as `[A]_v`, which TLC checks on every step it generates,
    /// with the PROPERTY's name
    pub(crate) action_props: Vec<(String, Expr)>,
    /// Each conjunct of a PROPERTY that only the liveness pass decides, in the cfg's order
    pub(crate) temporal: Vec<TemporalPart>,
    /// The SPECIFICATION's fairness conjuncts, which the liveness pass reads; none for INIT and
    /// NEXT
    pub(crate) fairness: Vec<Expr>,
    pub(crate) constraints: Vec<Expr>,
    /// The CONSTRAINTs' conjuncts, in the order TLC asks them
    pub(crate) conjuncts: Vec<crate::early::Conjunct>,
    pub(crate) action_constraints: Vec<Expr>,
    pub(crate) view: Option<Expr>,
    pub(crate) symmetry: Option<Expr>,
    /// Each ASSUME, with where it is (`line l, col c to ... of module M`)
    pub(crate) assumes: Vec<(String, Expr)>,
    /// The constant definitions TLC evaluates at startup for what they print, set, read,
    /// write, run or make
    pub(crate) startup: Vec<OpId>,
    /// Whether the check writes files and starts processes
    pub(crate) effects: EffectPolicy,
    /// The model values the cfg defines, which CBOR's decoder reads back
    pub(crate) model_values: HashSet<String>,
    /// How many strings and names were interned when the spec loaded, before evaluation
    /// made any
    pub(crate) interned_at_load: usize,
    /// Whether a record TLC prints unnormalized may show another order than tier 0's
    pub(crate) record_order: RecordOrder,
    pub(crate) check_deadlock: bool,
    /// Why each PROPERTY is checked as it is, as the generator words it
    pub(crate) notes: Vec<String>,
}

/// A conjunct of a PROPERTY beyond `[]P`, `[][A]_v` and state predicates
pub(crate) struct TemporalPart {
    /// The PROPERTY's name, which a violation reports
    pub(crate) property: String,
    /// Whether it is the PROPERTY's whole formula, through definitions without parameters,
    /// rather than one of the conjuncts a conjunction holds
    pub(crate) whole: bool,
    pub(crate) expr: Expr,
}

/// An INVARIANT or PROPERTY whose definition is constant, which TLC computes as it reads
/// the cfg (`SpecProcessor.processConfigInvariants` and `processConfigProps`)
pub(crate) struct ConstantCheck {
    pub(crate) kind: CheckKind,
    /// The name the cfg gives it
    pub(crate) name: String,
    pub(crate) op: OpId,
}

/// Which cfg entry a [`ConstantCheck`] is, as TLC's message names it
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum CheckKind {
    Invariant,
    Property,
}

impl CheckKind {
    /// How TLC's message names the entry
    pub(crate) fn word(self) -> &'static str {
        match self {
            CheckKind::Invariant => "invariant",
            CheckKind::Property => "property",
        }
    }
}

/// A conjunct of a PROPERTY that TLC checks as it searches, rather than in its liveness pass,
/// with the name of the innermost definition it was reached through, which TLC reports a
/// violation under when the conjunct is that definition's whole body (else it reports the
/// conjunct's place in the source)
enum Part<'a> {
    /// `[]P` for a state predicate P, which TLC checks on every state as an invariant: under
    /// P's name when P is a definition's, else under the innermost definition holding the `[]`
    Always(&'a str, &'a Ast),
    /// A state predicate, which TLC checks on the initial states
    Init(&'a str, &'a Ast),
    /// `[A]_v` of a `[][A]_v`, which TLC checks on every step it generates
    Action(&'a str, &'a Ast),
    /// A temporal conjunct beyond these, which only a liveness check decides, and whether it
    /// is the PROPERTY's whole formula
    Live(bool, &'a Ast),
}

/// How to load and check a spec, beyond the spec and cfg themselves
#[derive(Clone, Debug, Default)]
pub struct Options {
    /// Directories searched for modules before the spec's own, in order, as TLC searches its
    /// working directory first
    pub lib_first: Vec<PathBuf>,
    /// Directories searched for modules after the spec's own, in order
    pub libs: Vec<PathBuf>,
    /// Leave the PROPERTIES that need the liveness pass unchecked, with a note, rather than
    /// refuse the spec (`--skip-liveness`)
    pub skip_liveness: bool,
    /// Report no deadlock whatever the cfg says (`--no-deadlock`)
    pub no_deadlock: bool,
    /// Whether the check writes files and starts processes as TLC does, or refuses the spec
    /// at the first operator that would
    pub effects: EffectPolicy,
}

/// A load's result: a refusal, or an error in the spec or cfg as TLC reports it
type L<T> = Result<T, Stop>;

/// A SPECIFICATION's initial predicates, next-state action and fairness conjuncts
type SpecParts<'b> = (Vec<&'b Ast>, &'b Ast, Vec<&'b Ast>);

fn unsupported(why: impl Into<String>) -> Stop {
    Stop::Unsupported(why.into())
}

/// An error in the cfg, which TLC reports before it checks anything (exit 151)
fn config(why: impl Into<String>) -> Stop {
    Stop::Config(why.into())
}

/// How many definitions deep a walk of a SPECIFICATION or PROPERTY formula follows names: a
/// recursive definition there overflows TLC's own stack, so tier 0 refuses it
const UNFOLD_DEPTH: u32 = 64;

/// The refusal of a SPECIFICATION or PROPERTY that names itself through its definitions
fn cyclic(what: &str) -> Stop {
    unsupported(format!(
        "a {what} whose definitions name each other more than {UNFOLD_DEPTH} deep"
    ))
}

fn value_err(f: Fault) -> Stop {
    unsupported(f.message().to_string())
}

/// Loads the spec `spec` under the cfg `cfg`
pub fn load(spec: &Path, cfg_path: &Path, opts: &Options) -> L<Program> {
    let cfg =
        cfg::parse_file(cfg_path).map_err(|d| match cfg::out_of_range_numeral(&d.diagnostic) {
            Some(n) => too_big(n),
            None => config(d.to_string()),
        })?;
    let path = opts
        .lib_first
        .iter()
        .cloned()
        .map(SearchDir::Dir)
        .chain([SearchDir::RootDir])
        .chain(opts.libs.iter().cloned().map(SearchDir::Dir))
        .collect();
    let library = bundled::all().fold(Library::with_path(path), |lib, (n, src)| {
        lib.with_module(n, src)
    });
    let checked = check_file(spec, &library);
    if !checked.accepted() {
        let errors: Vec<String> = checked.errors().iter().map(ToString::to_string).collect();
        return Err(Stop::Spec(errors.join("\n")));
    }
    // the interpreter evaluates a STANDARD module natively or skips it, so a local copy TLC
    // would load in its place is refused unless it is the built-in text, as the generator
    // refuses one (`gen/src/shadow.rs`), whose refusal or verdict then stands
    if let Some(file) = checked.sources().iter().find(|f| {
        STANDARD.contains(&&*f.name)
            && !f.standard
            && !warpspec_syntax::standard_source(&f.name)
                .or_else(|| bundled::source(&f.name))
                .is_some_and(|b| b.lines().eq(f.text.lines()))
    }) {
        return Err(unsupported(format!(
            "the local copy of the standard module {}, which differs from the built-in one the interpreter evaluates in its place",
            file.name
        )));
    }
    // a selector `I!Def!lab` is defined in the module that defines Def, so each module defines
    // the selections every loaded module writes
    let mut selections = lower::Selections::default();
    for file in checked.sources() {
        if !STANDARD.contains(&&*file.name)
            && let Ok(s) = lower::Selections::of(&file.module)
        {
            selections.extend(s);
        }
    }
    let mut sources: HashMap<String, Result<Module, String>> = HashMap::new();
    for file in checked.sources() {
        if STANDARD.contains(&&*file.name) {
            continue;
        }
        let lowered = lower::lower_selecting(&file.module, &selections);
        // TLC reads every numeral of the modules it loads before it computes a state
        let numeral = match &lowered {
            Err(e) => lower::too_big_numeral(e).map(str::to_string),
            Ok(m) => numeral_past_i32(m).map(|n| n.to_string()),
        };
        if let Some(n) = numeral {
            return Err(too_big(&n));
        }
        let lowered = lowered.map_err(|e| e.to_string());
        if let Ok(m) = &lowered {
            let mut inner: Vec<&Module> = m.inner.iter().collect();
            while let Some(x) = inner.pop() {
                inner.extend(&x.inner);
                if STANDARD.contains(&x.name.as_str()) || sources.contains_key(&x.name) {
                    return Err(unsupported(format!(
                        "a nested module is named {}, as another loaded module is",
                        x.name
                    )));
                }
                sources.insert(x.name.clone(), Ok(x.clone()));
            }
        }
        sources.entry(file.name.to_string()).or_insert(lowered);
    }

    let mut out = Vec::new();
    let mut skipped = HashSet::new();
    load_module(&sources, checked.root(), &mut out, &mut skipped)?;
    let locals = local_names(&sources, checked.root());

    let interner = Interner::with_order(
        cfg_names(&cfg).chain(warpspec_syntax::tlc_interned_names(spec, &library)),
    );
    Loader::new(&cfg, &out, skipped, &locals, interner)?.finish(&cfg, opts)
}

/// The names a module other than the root defines LOCALly, itself or by a LOCAL INSTANCE,
/// which its importers never see. The loaded modules share one namespace, so such a name
/// would hide a standard operator of the same name from the modules that read that one
fn local_names(sources: &HashMap<String, Result<Module, String>>, root: &str) -> HashSet<String> {
    // the definitions module `name` and the modules it extends bring
    fn defined(
        sources: &HashMap<String, Result<Module, String>>,
        name: &str,
        seen: &mut HashSet<String>,
        out: &mut HashSet<String>,
    ) {
        if !seen.insert(name.to_string()) {
            return;
        }
        if let Some(Ok(m)) = sources.get(name) {
            out.extend(m.defs.iter().map(|d| d.name.clone()));
            for e in &m.extends {
                defined(sources, e, seen, out);
            }
        }
    }
    let mut names = HashSet::new();
    for (name, m) in sources {
        let Ok(m) = m else { continue };
        if name == root {
            continue;
        }
        for d in &m.decls {
            match d {
                Decl::Sym {
                    name, local: true, ..
                } => {
                    names.insert(name.clone());
                }
                Decl::Instance {
                    name,
                    module,
                    local: true,
                } if name.is_empty() => {
                    defined(sources, module, &mut HashSet::new(), &mut names);
                }
                _ => {}
            }
        }
    }
    names
}

/// A numeral outside TLC's 32-bit integers, which TLC rejects as it reads the spec or cfg and
/// the compiled pipeline reports in TLC's words under `--tlc-ints`, else encodes
fn too_big(numeral: &str) -> Stop {
    unsupported(format!(
        "the numeral {numeral}, outside TLC's 32-bit integers, which TLC rejects before it computes a state"
    ))
}

/// The first numeral of `m`, or of a module nested in it, outside TLC's 32-bit integers
fn numeral_past_i32(m: &Module) -> Option<i64> {
    fn walk(a: &Ast) -> Option<i64> {
        match a {
            Ast::Num(n) if i32::try_from(*n).is_err() => Some(*n),
            _ => lower::children(a).into_iter().find_map(walk),
        }
    }
    m.defs
        .iter()
        .map(|d| &d.body)
        .chain(m.assumes.iter().map(|a| &a.expr))
        .chain(
            m.instances
                .iter()
                .flat_map(|i| i.subs.iter().map(|(_, e)| e)),
        )
        .find_map(walk)
        .or_else(|| m.inner.iter().find_map(numeral_past_i32))
}

/// The strings and model values of the cfg, which TLC interns before the spec's names
fn cfg_names(cfg: &Config) -> impl Iterator<Item = String> + '_ {
    fn values(v: &cfg::Value, out: &mut Vec<String>) {
        match v {
            cfg::Value::Str(s) | cfg::Value::Model(s) => out.push(s.clone()),
            cfg::Value::Set(xs) | cfg::Value::Tuple(xs) => xs.iter().for_each(|x| values(x, out)),
            cfg::Value::Int(_) | cfg::Value::Bool(_) => {}
        }
    }
    let mut names = Vec::new();
    for c in &cfg.constants {
        match c {
            Constant::Value { value, .. } => values(value, &mut names),
            Constant::Point { args, value, .. } => {
                args.iter().for_each(|a| values(a, &mut names));
                values(value, &mut names);
            }
            Constant::Replace { .. } => {}
        }
    }
    names.into_iter()
}

/// Loads module `name` and those it extends into `out`, expanding its instances; a
/// parameterized instance or one that does not expand is named in `skipped`, so its uses
/// are refused where they are evaluated
fn load_module(
    sources: &HashMap<String, Result<Module, String>>,
    name: &str,
    out: &mut Vec<Module>,
    skipped: &mut HashSet<String>,
) -> L<()> {
    if out.iter().any(|m| m.name == name) || STANDARD.contains(&name) {
        return Ok(());
    }
    let mut m = match sources.get(name) {
        Some(Ok(m)) => m.clone(),
        Some(Err(e)) => return Err(unsupported(format!("module {name}: {e}"))),
        None => return Err(unsupported(format!("module {name} not found"))),
    };
    // `THEOREM T == e` is the definition `T!:`; TLA+ also lets `T` name e
    let theorems: Vec<Rc<Def>> = m
        .defs
        .iter()
        .filter_map(|d| {
            let n = d.name.strip_suffix(lower::THEOREM_STATEMENT)?;
            (!m.defs.iter().any(|x| x.name == n)).then(|| {
                Rc::new(Def {
                    name: n.to_string(),
                    params: vec![],
                    op_arity: vec![],
                    body: d.body.clone(),
                })
            })
        })
        .collect();
    m.defs.extend(theorems);
    for e in m.extends.clone() {
        load_module(sources, &e, out, skipped)?;
    }
    // the definitions an expansion copied from the instantiated modules, whose symbols are
    // resolved there already
    let mut copied: Vec<Range<usize>> = Vec::new();
    for inst in m.instances.clone() {
        let key = if inst.name.is_empty() {
            inst.module.clone()
        } else {
            inst.name.clone()
        };
        if !inst.params.is_empty() {
            skipped.insert(key);
            continue;
        }
        let mut group = Vec::new();
        if load_module(sources, &inst.module, &mut group, skipped).is_err()
            || primes_apart(&inst, &group)
        {
            skipped.insert(key);
            continue;
        }
        match lower::expand(&inst, &group) {
            Ok(x) => {
                let start = m.defs.len();
                copied.push(start + inst.subs.len()..start + x.defs.len());
                m.defs.extend(x.defs);
                m.origins.extend(x.origins);
            }
            Err(_) => {
                skipped.insert(key);
            }
        }
    }
    // lowering the module alone resolved the operator symbols it binds itself; those the
    // modules it extends or instantiates bind are resolved here
    let visible: HashSet<String> = out
        .iter()
        .chain(std::iter::once(&m))
        .flat_map(|x| {
            x.defs
                .iter()
                .map(|d| d.name.clone())
                .chain(x.constants.iter().cloned())
        })
        .collect();
    let user = |n: &str| visible.contains(n);
    m.defs = m
        .defs
        .iter()
        .enumerate()
        .map(|(k, d)| {
            if copied.iter().any(|r| r.contains(&k)) {
                d.clone()
            } else {
                Rc::new(lower::resolve_def_symbols(d, &user))
            }
        })
        .collect();
    for a in &mut m.assumes {
        a.expr = lower::resolve_symbols(&a.expr, &user);
    }
    out.push(m);
    Ok(())
}

/// Whether instance `inst` of the modules `group` evaluates an ENABLED, stated or implied by
/// a `WF` or `SF`, that TLC takes over the instantiated module's own variables, which a
/// substitution making two of them one, or one an expression, primes apart
/// (`specs/regress/EnabledLetScope.tla`, `specs/regress/FairScope.tla`); the interpreter
/// does not model that, so it refuses such an instance's uses
fn primes_apart(inst: &lower::Instance, group: &[Module]) -> bool {
    let vars: HashSet<&String> = group.iter().flat_map(|g| &g.variables).collect();
    let mut onto = HashSet::new();
    let mut merged = false;
    for v in &vars {
        let target = match inst.subs.iter().find(|(n, _)| n == *v) {
            Some((_, Ast::Ident(x))) => x.as_str(),
            Some(_) => {
                merged = true;
                continue;
            }
            // an implicit substitution, by the variable of the same name
            None => v.as_str(),
        };
        merged |= !onto.insert(target);
    }
    merged
        && group
            .iter()
            .flat_map(|g| &g.defs)
            .any(|d| has_enabled(&d.body))
}

fn has_enabled(a: &Ast) -> bool {
    matches!(a, Ast::Temporal("ENABLED" | "WF" | "SF", _))
        || lower::children(a).into_iter().any(has_enabled)
}

/// The definitions of every loaded module in one namespace, and the cfg's bindings
struct Loader<'a> {
    modules: &'a [Module],
    defs: Vec<Rc<Def>>,
    /// Each definition's module of origin and its name there
    origins: Vec<(String, String)>,
    index: HashMap<String, OpId>,
    ambiguous: HashMap<String, String>,
    vars: HashMap<String, u32>,
    var_names: Vec<String>,
    consts: HashMap<String, Value>,
    replace: HashMap<String, String>,
    skipped: HashSet<String>,
    interner: Interner,
}

impl<'a> Loader<'a> {
    fn new(
        cfg: &Config,
        modules: &'a [Module],
        skipped: HashSet<String>,
        locals: &HashSet<String>,
        interner: Interner,
    ) -> L<Self> {
        let mut l = Loader {
            modules,
            defs: Vec::new(),
            origins: Vec::new(),
            index: HashMap::new(),
            ambiguous: HashMap::new(),
            vars: HashMap::new(),
            var_names: Vec::new(),
            consts: HashMap::new(),
            replace: HashMap::new(),
            skipped,
            interner,
        };
        for m in modules {
            for d in &m.defs {
                let origin = m
                    .origins
                    .get(&d.name)
                    .cloned()
                    .unwrap_or_else(|| (m.name.clone(), d.name.clone()));
                match l.index.get(&d.name) {
                    Some(&id) if *l.defs[id as usize] == **d => {}
                    // a LOCAL definition may share its name with another module's, and each
                    // module reads its own, which one namespace cannot tell apart
                    Some(_) => {
                        l.ambiguous.insert(
                            d.name.clone(),
                            format!("{}, which two loaded modules define differently", d.name),
                        );
                    }
                    None => {
                        l.index.insert(d.name.clone(), l.defs.len() as OpId);
                        l.defs.push(d.clone());
                        l.origins.push(origin);
                    }
                }
            }
            for v in &m.variables {
                if !l.vars.contains_key(v) {
                    l.vars.insert(v.clone(), l.var_names.len() as u32);
                    l.var_names.push(v.clone());
                }
            }
        }
        // a LOCAL definition named like a standard operator is its own module's, and the
        // standard one everyone else's, which one namespace cannot tell apart
        for n in locals.iter().filter(|n| is_standard_op(n)) {
            l.ambiguous.insert(
                n.clone(),
                format!("{n}, which a module defines LOCALly while others read the standard {n}"),
            );
        }
        let declared: HashSet<&str> = modules
            .iter()
            .flat_map(|m| m.constants.iter().chain(&m.variables))
            .map(String::as_str)
            .collect();
        if let Some(d) = l.defs.iter().find(|d| declared.contains(d.name.as_str())) {
            return Err(unsupported(format!(
                "{} is both declared and defined by the loaded modules",
                d.name
            )));
        }
        l.bind_constants(cfg)?;
        Ok(l)
    }

    /// The cfg's `X = v` and `X <- Y`, after checking every declared constant has one
    fn bind_constants(&mut self, cfg: &Config) -> L<()> {
        for c in &cfg.constants {
            match c {
                Constant::Value {
                    name,
                    module: None,
                    value,
                } => {
                    let v = self.cfg_value(value)?;
                    self.consts.insert(name.name.clone(), v);
                }
                Constant::Replace {
                    name,
                    module: None,
                    by,
                } => {
                    let declared = self.modules.iter().any(|m| m.constants.contains(&by.name));
                    if !self.index.contains_key(&by.name)
                        && !is_standard_op(&by.name)
                        && !declared
                        && literal(&by.name).is_none()
                    {
                        return Err(config(format!(
                            "the cfg replaces {name} by {by}, which the spec does not define"
                        )));
                    }
                    // TLC refuses a replacement that takes another number of arguments than
                    // what it replaces, whether or not the spec applies it
                    if let (Some(a), Some(b)) = (self.arity(&name.name), self.arity(&by.name))
                        && a != b
                    {
                        return Err(config(format!(
                            "The configuration file substitutes for {name} with {by} of different number of arguments."
                        )));
                    }
                    self.replace.insert(name.name.clone(), by.name.clone());
                }
                _ => {
                    return Err(unsupported(format!(
                        "the cfg entry for {}, scoped to a module or at a point",
                        c.name()
                    )));
                }
            }
        }
        // a name replaced by another that is itself replaced is TLC's error
        if let Some(by) = self
            .replace
            .values()
            .find(|b| self.replace.contains_key(*b))
        {
            return Err(config(format!(
                "In the configuration file, the identifier {by} appears\non the right-hand side of a <- after already appearing on the\nleft-hand side of one."
            )));
        }
        // a replacement outranks a value for the same constant, in either order; a constant
        // replaced by another constant takes that one's value
        let replaced: Vec<(String, String)> = self
            .replace
            .iter()
            .map(|(n, b)| (n.clone(), b.clone()))
            .collect();
        for (n, by) in replaced {
            self.consts.remove(&n);
            if let Some(v) = literal(&by) {
                self.replace.remove(&n);
                self.consts.insert(n, v.map_err(value_err)?);
            } else if let Some(v) = self.consts.get(&by).cloned() {
                self.replace.remove(&n);
                self.consts.insert(n, v);
            } else if !self.index.contains_key(&by) && !is_standard_op(&by) {
                return Err(config(format!(
                    "the constant {by}, which the cfg gives no value"
                )));
            }
        }
        for m in self.modules {
            for k in &m.constants {
                if !self.consts.contains_key(k) && !self.replace.contains_key(k) {
                    return Err(config(format!(
                        "the constant {k}, which the cfg gives no value"
                    )));
                }
            }
        }
        // TLC ignores a value for a name the spec does not have (a cfg's model values often
        // come as `v = v`), but not a replacement of one
        for n in self.replace.keys() {
            let declared = self.modules.iter().any(|m| m.constants.contains(n));
            if !declared && !self.index.contains_key(n) {
                return Err(config(format!(
                    "In the configuration file, the identifier {n} does not appear in the specification"
                )));
            }
        }
        Ok(())
    }

    fn cfg_value(&self, v: &cfg::Value) -> L<Value> {
        Ok(match v {
            cfg::Value::Int(n) => Value::Int(i64::from(*n)),
            cfg::Value::Str(s) => Value::Str(self.interner.atom(s)),
            cfg::Value::Bool(b) => Value::Bool(*b),
            cfg::Value::Model(m) => Value::Model(self.interner.atom(m)),
            cfg::Value::Set(xs) => Value::set(
                xs.iter()
                    .map(|x| self.cfg_value(x))
                    .collect::<L<Vec<_>>>()?,
            )
            .map_err(value_err)?,
            cfg::Value::Tuple(xs) => Value::seq(
                xs.iter()
                    .map(|x| self.cfg_value(x))
                    .collect::<L<Vec<_>>>()?,
            )
            .map_err(value_err)?,
        })
    }

    /// The definition a name means, after the cfg's replacements
    /// How many arguments `n` takes as the spec defines or declares it, or as a standard
    /// operator, before any replacement
    fn arity(&self, n: &str) -> Option<usize> {
        if let Some(&id) = self.index.get(n) {
            return Some(self.defs[id as usize].params.len());
        }
        if let Some(m) = self
            .modules
            .iter()
            .find(|m| m.constants.iter().any(|c| c == n))
        {
            return Some(m.constant_arity.get(n).copied().unwrap_or(0));
        }
        crate::compile::builtin(n).map(|(_, k)| k)
    }

    fn def_named(&self, n: &str) -> Option<(OpId, &Rc<Def>)> {
        if self.consts.contains_key(n) || self.ambiguous.contains_key(n) {
            return None;
        }
        let n = self.replace.get(n).map_or(n, String::as_str);
        let id = *self.index.get(n)?;
        Some((id, &self.defs[id as usize]))
    }

    /// Whether `a` is above SANY's constant level through the definitions it names: it reads
    /// a variable, or a prime, UNCHANGED, `[A]_v`, `\cdot`, ENABLED or a temporal operator
    /// raises it
    fn above_constant(&self, a: &Ast, seen: &mut HashSet<usize>) -> bool {
        match a {
            Ast::Prime(_) | Ast::Unchanged(_) | Ast::BoxAction(..) | Ast::Temporal(..) => {
                return true;
            }
            Ast::Bin(op, ..) if *op == "\\cdot" => return true,
            _ => {}
        }
        if lower::children(a)
            .into_iter()
            .any(|c| self.above_constant(c, seen))
        {
            return true;
        }
        let (Ast::Ident(n) | Ast::Apply(n, _)) = a else {
            return false;
        };
        if self.vars.contains_key(n.as_str()) {
            return true;
        }
        match self.def_named(n) {
            Some((id, d)) if seen.insert(id as usize) => self.above_constant(&d.body, seen),
            _ => false,
        }
    }

    /// `a` with a name of a definition without parameters replaced by its body, until it is
    /// no such name
    fn unfold<'b>(&'b self, a: &'b Ast) -> &'b Ast {
        let mut a = a;
        for _ in 0..64 {
            match a {
                Ast::Ident(n) if !self.vars.contains_key(n) => match self.def_named(n) {
                    Some((_, d)) if d.params.is_empty() => a = &d.body,
                    _ => break,
                },
                _ => break,
            }
        }
        a
    }

    fn finish(self, cfg: &Config, opts: &Options) -> L<Program> {
        let op_params: Vec<Vec<u32>> = self
            .defs
            .iter()
            .map(|d| d.op_arity.iter().map(|&a| a as u32).collect())
            .collect();
        // TLC binds a Java override by the module and name of the definition, wherever the
        // module's source comes from, and a cfg replacement `Op <- R` calls R, as TLC does
        let natives: HashMap<String, (Bi, Vec<u32>)> = self
            .index
            .iter()
            .filter(|(name, _)| !self.replace.contains_key(*name))
            .filter_map(|(name, &id)| {
                let (om, on) = &self.origins[id as usize];
                let native = match crate::compile::native(on) {
                    Some((bi, arities)) if om == "Folds" => (bi, arities.to_vec()),
                    _ => {
                        let (op, n) = Java::of(om, on)?;
                        (Bi::Java(op), vec![0; n])
                    }
                };
                (native.1.len() == op_params[id as usize].len()).then(|| (name.clone(), native))
            })
            .collect();
        let g = Globals {
            vars: &self.vars,
            consts: &self.consts,
            replace: &self.replace,
            ops: &self.index,
            op_params: &op_params,
            ambiguous: &self.ambiguous,
            natives: &natives,
            skipped: &self.skipped,
            interner: &self.interner,
        };
        let mut ops: Vec<OpDef> = self
            .defs
            .iter()
            .zip(&self.origins)
            .zip(&op_params)
            .map(|((d, (om, on)), params)| {
                let java = bundled::refused(om, on)
                    || JAVA_DIFFERS.iter().any(|(m, o)| m == om && o == on);
                // an operator computed natively runs where it is applied; its definition,
                // which says something else, is never evaluated, even passed as an argument
                let body = if Java::of(om, on).is_some() {
                    Expr::Unsupported(Rc::from(format!(
                        "{om}!{on} passed as an operator, which tier 0 computes only where it is applied"
                    )))
                } else if java {
                    Expr::Unsupported(Rc::from(format!("{om}!{on}, which TLC computes in Java")))
                } else {
                    Compiler::new(&g).def(d)
                };
                OpDef {
                    name: d.name.clone(),
                    params: params.clone(),
                    body,
                    constant: false,
                    kept: false,
                    memo: RefCell::new(None),
                }
            })
            .collect();
        let levels = op_levels(&ops);
        let volatile = op_volatile(&ops);
        for ((op, &l), &v) in ops.iter_mut().zip(&levels).zip(&volatile) {
            op.constant = l == 0;
            op.kept = op.constant && !v;
        }
        let top = |a: &Ast| Compiler::new(&g).top(a);
        let level = |e: &Expr| level_of(e, &levels);

        if cfg.specification.is_some() && (cfg.init.is_some() || cfg.next.is_some()) {
            return Err(config(
                "the cfg names SPECIFICATION and INIT or NEXT, where TLC takes one or the other",
            ));
        }
        for (what, set) in [
            ("POSTCONDITION", !cfg.postconditions.is_empty()),
            ("_PERIODIC", cfg.periodic.is_some()),
        ] {
            if set {
                return Err(unsupported(format!("the cfg's {what}")));
            }
        }
        let named = |what: &str, n: &cfg::Name| -> L<OpId> {
            match self.def_named(n.as_str()) {
                Some((id, d)) if d.params.is_empty() => Ok(id),
                _ => Err(config(format!(
                    "the {what} {n} named in the cfg is not defined in the spec"
                ))),
            }
        };
        let mut fairness = Vec::new();
        let (init, next) = match (&cfg.specification, &cfg.init, &cfg.next) {
            (Some(s), _, _) => {
                let (_, d) = self
                    .def_named(s.as_str())
                    .filter(|(_, d)| d.params.is_empty())
                    .ok_or_else(|| {
                        config(format!(
                            "the SPECIFICATION {s} named in the cfg is not defined in the spec"
                        ))
                    })?;
                let (inits, next, fair) = self.spec_parts(&d.body)?;
                fairness = fair.into_iter().map(top).collect();
                let init = match inits.len() {
                    0 => return Err(unsupported("a SPECIFICATION with no initial predicate")),
                    1 => top(inits[0]),
                    _ => top(&Ast::And(inits.into_iter().cloned().collect())),
                };
                (init, top(next))
            }
            (None, Some(i), Some(n)) => {
                let (init, next) = (named("INIT", i)?, named("NEXT", n)?);
                // TLC refuses a constant INIT or NEXT, by SANY's level, which the compiled tree
                // cannot give where it holds a refusal; without variables both always are
                let constant = |n: &cfg::Name| {
                    !self.above_constant(&Ast::Ident(n.name.clone()), &mut HashSet::new())
                };
                if constant(i) {
                    return Err(config(format!(
                        "The initial predicate {i} cannot be a constant."
                    )));
                }
                if constant(n) {
                    return Err(config(format!(
                        "The next state action {n} cannot be a constant."
                    )));
                }
                (Expr::Call(init, Vec::new()), Expr::Call(next, Vec::new()))
            }
            (None, None, None) if self.var_names.is_empty() => {
                let listed = [
                    ("INVARIANT", !cfg.invariants.is_empty()),
                    ("PROPERTY", !cfg.properties.is_empty()),
                    ("CONSTRAINT", !cfg.constraints.is_empty()),
                    ("ACTION_CONSTRAINT", !cfg.action_constraints.is_empty()),
                    ("SYMMETRY", cfg.symmetry.is_some()),
                ];
                if let Some((what, _)) = listed.iter().find(|(_, set)| *set) {
                    return Err(config(format!(
                        "the cfg names {what} but neither SPECIFICATION nor INIT and NEXT"
                    )));
                }
                // with no variables and no behavior, TLC checks the ASSUMEs and finds no state
                (Expr::Lit(Value::FALSE), Expr::Lit(Value::FALSE))
            }
            _ => {
                return Err(config(
                    "the cfg names neither SPECIFICATION nor INIT and NEXT",
                ));
            }
        };
        // TLC finds no state for a spec with no variables, whatever its Init; one that might
        // print or set a register computing Init is left to the compiled tier
        let (init, next) = if self.var_names.is_empty() {
            if has_effects(&init) || ops.iter().any(|op| has_effects(&op.body)) {
                return Err(unsupported(
                    "an Init with effects on a spec with no variables",
                ));
            }
            (Expr::Lit(Value::FALSE), Expr::Lit(Value::FALSE))
        } else {
            (init, next)
        };

        let mut invariants = Vec::new();
        let state_level = |what: &str, n: &cfg::Name| -> L<Expr> {
            let id = named(what, n)?;
            if levels[id as usize] > 1 {
                return Err(unsupported(format!(
                    "the {what} {n}, which is not a state predicate"
                )));
            }
            Ok(Expr::Call(id, Vec::new()))
        };
        // a declared constant the cfg gives a value may name an INVARIANT or PROPERTY: TLC
        // checks nothing for TRUE and stops on any other value as it reads the cfg
        let valued = |what: &str, n: &cfg::Name| -> L<bool> {
            let declared = self.modules.iter().any(|m| m.constants.contains(&n.name));
            match self.consts.get(&n.name) {
                Some(Value::Bool(true)) if declared => Ok(true),
                Some(_) if declared => Err(config(format!("The {what} of {n} is equal to FALSE"))),
                _ => Ok(false),
            }
        };
        // TLC computes a constant definition at startup and checks the value it got as it
        // reads the cfg; one whose computation fails stays a predicate checked per state, as
        // does a constant the cfg replaces by a definition
        let startup_check = |kind: CheckKind, n: &cfg::Name, id: OpId| {
            (ops[id as usize].kept && !self.replace.contains_key(&n.name)).then(|| ConstantCheck {
                kind,
                name: n.name.clone(),
                op: id,
            })
        };
        let mut constant_checks = Vec::new();
        for n in &cfg.invariants {
            if valued("invariant", n)? {
                continue;
            }
            let e = state_level("INVARIANT", n)?;
            if let Expr::Call(id, _) = e {
                constant_checks.extend(startup_check(CheckKind::Invariant, n, id));
            }
            invariants.push((n.name.clone(), e));
        }
        let mut notes = Vec::new();
        let mut unchecked = Vec::new();
        let (mut init_props, mut action_props) = (Vec::new(), Vec::new());
        let mut temporal = Vec::new();
        for n in &cfg.properties {
            if valued("property", n)? {
                continue;
            }
            let (id, d) = self
                .def_named(n.as_str())
                .filter(|(_, d)| d.params.is_empty())
                .ok_or_else(|| {
                    config(format!(
                        "the PROPERTY {n} named in the cfg is not defined in the spec"
                    ))
                })?;
            constant_checks.extend(startup_check(CheckKind::Property, n, id));
            let liveness = || {
                unsupported(format!(
                    "the PROPERTY {n}, which conjoins more than []P, [][A]_v and state predicates"
                ))
            };
            let mut parts = Vec::new();
            self.safety_parts(n.as_str(), &d.body, true, &mut parts, 0)?;
            if opts.skip_liveness {
                // only []P stays checked, as an invariant; initial, action and temporal
                // conjuncts are left to a check with liveness on, as the compiled tier does
                if parts.iter().any(|p| !matches!(p, Part::Always(..))) {
                    unchecked.push(n.name.clone());
                }
                parts.retain(|p| matches!(p, Part::Always(..)));
                if parts.is_empty() {
                    continue;
                }
            }
            let (mut always, mut inits, mut actions) = (Vec::new(), Vec::new(), Vec::new());
            let mut temporal_here = 0;
            for part in parts {
                let (name, e, most, out) = match part {
                    Part::Always(name, p) => (name, top(p), 1, &mut always),
                    Part::Init(name, p) => (name, top(p), 1, &mut inits),
                    Part::Action(name, a) => (name, top(a), 2, &mut actions),
                    Part::Live(whole, a) => {
                        temporal.push(TemporalPart {
                            property: n.name.clone(),
                            whole,
                            expr: top(a),
                        });
                        temporal_here += 1;
                        continue;
                    }
                };
                if level(&e) > most {
                    return Err(liveness());
                }
                out.push((name.to_string(), e));
            }
            let mut how = Vec::new();
            if !always.is_empty() {
                how.push("[]P checked as an invariant");
            }
            if !inits.is_empty() {
                how.push("state predicate checked on the initial states");
            }
            if !actions.is_empty() {
                how.push("[][A]_v checked on every step");
            }
            if temporal_here > 0 {
                how.push("temporal formula checked over the state graph");
            }
            notes.push(format!("PROPERTY {n}: {}", how.join(", ")));
            invariants.extend(always);
            init_props.extend(inits);
            action_props.extend(actions);
        }
        if !unchecked.is_empty() {
            notes.push(format!(
                "SAFETY ONLY: PROPERTY {} not checked (--skip-liveness)",
                unchecked.join(", ")
            ));
        }
        let constraints = cfg
            .constraints
            .iter()
            .map(|n| state_level("CONSTRAINT", n))
            .collect::<L<Vec<_>>>()?;
        let action_constraints = cfg
            .action_constraints
            .iter()
            .map(|n| {
                let id = named("ACTION_CONSTRAINT", n)?;
                if levels[id as usize] > 2 {
                    return Err(unsupported(format!("the ACTION_CONSTRAINT {n}")));
                }
                Ok(Expr::Call(id, Vec::new()))
            })
            .collect::<L<Vec<_>>>()?;
        let view = cfg
            .view
            .as_ref()
            .map(|n| state_level("VIEW", n))
            .transpose()?;
        let symmetry = cfg
            .symmetry
            .as_ref()
            .map(|n| {
                let id = named("SYMMETRY", n)?;
                if levels[id as usize] > 0 {
                    return Err(unsupported(format!(
                        "the SYMMETRY {n}, which is not constant"
                    )));
                }
                Ok(Expr::Call(id, Vec::new()))
            })
            .transpose()?;
        // an ALIAS the cfg gives a value is an error TLC reports at each state it prints, as
        // the check's ALIAS pass does, not a reason to stop
        if let Some(n) = cfg
            .alias
            .as_ref()
            .filter(|n| !self.consts.contains_key(n.as_str()))
        {
            named("ALIAS", n)?;
        }
        if level(&init) > 1 {
            return Err(unsupported(
                "an initial predicate that is not a state predicate",
            ));
        }
        if level(&next) > 2 {
            return Err(unsupported("a next-state relation that is not an action"));
        }

        let mut assumes = Vec::new();
        for m in self.modules {
            for a in &m.assumes {
                assumes.push((format!("{} of module {}", a.range, m.name), top(&a.expr)));
            }
        }
        let effectful = op_reaching(&ops, is_effect);
        let startup: Vec<OpId> = ops
            .iter()
            .enumerate()
            .filter(|&(i, op)| op.kept && op.params.is_empty() && effectful[i])
            .map(|(i, _)| i as OpId)
            .collect();
        // TLC computes a cfg substitution's definition once for it, then each definition
        // of each module in its own order, so a write happens once more, or in another
        // order, than the root module's order tier 0 follows
        let writes = op_reaching(
            &ops,
            |e| matches!(e, Expr::Builtin(Bi::Java(j), _) if j.reach() == Reach::Writes),
        );
        if let Some(root) = self.modules.last() {
            for &id in &startup {
                let (om, on) = &self.origins[id as usize];
                if writes[id as usize] && *om != root.name {
                    return Err(unsupported(format!(
                        "{om}!{on}, a definition of another module than the root that writes a file at startup, which TLC computes in an order tier 0 does not reproduce"
                    )));
                }
            }
        }
        for (name, by) in &self.replace {
            if self.index.get(by).is_some_and(|&id| writes[id as usize]) {
                return Err(unsupported(format!(
                    "the cfg's {name} <- {by}, where {by} writes a file, which TLC does once for the substitution and again for the definition"
                )));
            }
        }
        if let Some(n) = &cfg.symmetry
            && self
                .index
                .get(&n.name)
                .is_some_and(|&id| writes[id as usize])
        {
            return Err(unsupported(format!(
                "the SYMMETRY {}, which writes a file, and which TLC computes again for the symmetry after startup",
                n.name
            )));
        }
        let mut model_values = HashSet::new();
        for c in &cfg.constants {
            match c {
                Constant::Value { value, .. } => model_names(value, &mut model_values),
                Constant::Point { args, value, .. } => {
                    args.iter().for_each(|a| model_names(a, &mut model_values));
                    model_names(value, &mut model_values);
                }
                Constant::Replace { .. } => {}
            }
        }

        let record_order = {
            let mut all: Vec<&Expr> = ops
                .iter()
                .zip(&self.origins)
                .filter(|(_, (om, on))| !MERGED_LITERALS.contains(&(om.as_str(), on.as_str())))
                .map(|(op, _)| &op.body)
                .collect();
            all.extend([&init, &next]);
            for list in [&invariants, &init_props, &action_props, &assumes] {
                all.extend(list.iter().map(|(_, e)| e));
            }
            all.extend(constraints.iter().chain(&action_constraints));
            all.extend(view.iter().chain(&symmetry));
            record_order(&all, &self.interner)
        };
        let conjuncts = crate::early::conjuncts(&ops, &constraints);

        let Loader {
            interner,
            var_names,
            ..
        } = self;
        let interned_at_load = interner.len();
        Ok(Program {
            record_order,
            effects: opts.effects,
            model_values,
            interned_at_load,
            interner,
            vars: var_names,
            ops,
            init,
            next,
            invariants,
            constant_checks,
            init_props,
            action_props,
            temporal,
            fairness,
            constraints,
            conjuncts,
            action_constraints,
            view,
            symmetry,
            assumes,
            startup,
            check_deadlock: cfg.check_deadlock() && !opts.no_deadlock,
            notes,
        })
    }

    /// The initial predicates, the next-state action and the fairness conjuncts of a
    /// SPECIFICATION `Init /\ [][Next]_v /\ fairness`, through definitions without parameters
    fn spec_parts<'b>(&'b self, body: &'b Ast) -> L<SpecParts<'b>> {
        let mut parts = (Vec::new(), None, Vec::new());
        self.walk_spec(body, &mut parts, 0)?;
        let (inits, next, fair) = parts;
        let next = next.ok_or_else(|| unsupported("a SPECIFICATION with no [][Next]_vars"))?;
        Ok((inits, next, fair))
    }

    fn walk_spec<'b>(
        &'b self,
        a: &'b Ast,
        parts: &mut (Vec<&'b Ast>, Option<&'b Ast>, Vec<&'b Ast>),
        depth: u32,
    ) -> L<()> {
        if depth > UNFOLD_DEPTH {
            return Err(cyclic("SPECIFICATION"));
        }
        if self.fairness(a, 0) {
            parts.2.push(a);
            return Ok(());
        }
        let (inits, next, _) = parts;
        match a {
            Ast::And(xs) => xs
                .iter()
                .try_for_each(|x| self.walk_spec(x, parts, depth + 1)),
            Ast::Temporal("[]", xs) => match xs.as_slice() {
                [Ast::BoxAction(n, _)] => {
                    if next.is_some() {
                        return Err(unsupported("a SPECIFICATION with two [][Next]_vars parts"));
                    }
                    *next = Some(&**n);
                    Ok(())
                }
                _ => Err(unsupported(
                    "[] of something other than [Next]_vars in SPECIFICATION",
                )),
            },
            Ast::Temporal(op, _) => Err(unsupported(format!(
                "the temporal operator {op} in SPECIFICATION"
            ))),
            Ast::Ident(n)
                if self
                    .spec_def(n)
                    .is_some_and(|d| self.has_temporal(&d.body, 0)) =>
            {
                let d = self.spec_def(n).expect("checked just above");
                self.walk_spec(&d.body, parts, depth + 1)
            }
            _ => {
                inits.push(a);
                Ok(())
            }
        }
    }

    fn spec_def(&self, n: &str) -> Option<&Rc<Def>> {
        self.def_named(n)
            .map(|(_, d)| d)
            .filter(|d| d.params.is_empty())
    }

    fn fairness(&self, a: &Ast, depth: u32) -> bool {
        if depth > UNFOLD_DEPTH {
            return false;
        }
        match a {
            Ast::Temporal("WF" | "SF", _) => true,
            Ast::Temporal("<>", xs) => matches!(
                xs.as_slice(),
                [Ast::Temporal("[]", ys)] if matches!(ys.as_slice(), [Ast::BoxAction(..)])
            ),
            Ast::And(xs) => xs.iter().all(|x| self.fairness(x, depth + 1)),
            Ast::Quant(_, _, body) => self.fairness(body, depth + 1),
            Ast::Ident(n) => self
                .spec_def(n)
                .is_some_and(|d| self.fairness(&d.body, depth + 1)),
            _ => false,
        }
    }

    fn has_temporal(&self, a: &Ast, depth: u32) -> bool {
        if depth > 64 {
            return false;
        }
        match a {
            Ast::Temporal(..) => true,
            Ast::And(xs) => xs.iter().any(|x| self.has_temporal(x, depth + 1)),
            Ast::Ident(n) => self
                .spec_def(n)
                .is_some_and(|d| self.has_temporal(&d.body, depth + 1)),
            _ => false,
        }
    }

    /// The conjuncts of `a`, through definitions without parameters, as TLC checks them: `[]P`
    /// and state predicates P, free of temporal operators and primes, `[][A]_v`, and
    /// [`Part::Live`] for each other conjunct, which only a liveness check decides; `whole`
    /// when no conjunction holds `a`
    fn safety_parts<'b>(
        &'b self,
        name: &'b str,
        a: &'b Ast,
        whole: bool,
        out: &mut Vec<Part<'b>>,
        depth: u32,
    ) -> L<()> {
        if depth > UNFOLD_DEPTH {
            return Err(cyclic("PROPERTY"));
        }
        match a {
            Ast::And(xs) => xs
                .iter()
                .try_for_each(|x| self.safety_parts(name, x, false, out, depth + 1))?,
            Ast::Temporal("[]", xs) if xs.len() == 1 => {
                // the name of the definition `[]` is applied to, through any others
                let (inner, x) = self.unfold_named(name, &xs[0]);
                match x {
                    // TLC checks `[][]P` through its tableau as it expands each state, so a
                    // deadlock or an error there comes first; it is not the invariant `[]P`
                    Ast::Temporal("[]", _) => out.push(Part::Live(whole, a)),
                    Ast::BoxAction(..) => out.push(Part::Action(inner, x)),
                    _ if self.primeless(&xs[0], 0) => {
                        // TLC names a violated []P by P when P is a bare name, one step only,
                        // be it a definition, variable, constant or TRUE and FALSE, and
                        // otherwise by the definition holding the `[]`
                        let by = match &xs[0] {
                            Ast::Ident(n) => n.as_str(),
                            Ast::Bool(true) => "TRUE",
                            Ast::Bool(false) => "FALSE",
                            _ => name,
                        };
                        out.push(Part::Always(by, &xs[0]));
                    }
                    _ => out.push(Part::Live(whole, a)),
                }
            }
            Ast::Ident(_) if !std::ptr::eq(self.unfold(a), a) => {
                let (inner, x) = self.unfold_named(name, a);
                self.safety_parts(inner, x, whole, out, depth + 1)?
            }
            Ast::Temporal(..) | Ast::BoxAction(..) => out.push(Part::Live(whole, a)),
            _ if self.primeless(a, 0) => out.push(Part::Init(name, a)),
            _ => out.push(Part::Live(whole, a)),
        }
        Ok(())
    }

    /// [`Self::unfold`], with the name of the last definition it unfolded, else `name`
    fn unfold_named<'b>(&'b self, name: &'b str, a: &'b Ast) -> (&'b str, &'b Ast) {
        let (mut name, mut a) = (name, a);
        for _ in 0..64 {
            match a {
                Ast::Ident(n) if !self.vars.contains_key(n) => match self.def_named(n) {
                    Some((_, d)) if d.params.is_empty() => (name, a) = (n.as_str(), &d.body),
                    _ => break,
                },
                _ => break,
            }
        }
        (name, a)
    }

    /// Whether `a` holds no prime, action or temporal operator, through zero-parameter
    /// definitions; the compiled predicate's level is checked again after
    fn primeless(&self, a: &Ast, depth: u32) -> bool {
        if depth > 64 {
            return false;
        }
        match a {
            Ast::Prime(_) | Ast::Unchanged(_) | Ast::BoxAction(..) | Ast::Temporal(..) => false,
            Ast::Ident(n) if !self.vars.contains_key(n) => match self.def_named(n) {
                Some((_, d)) if d.params.is_empty() => self.primeless(&d.body, depth + 1),
                _ => true,
            },
            _ => lower::children(a)
                .into_iter()
                .all(|c| self.primeless(c, depth + 1)),
        }
    }
}

/// The value of a built-in constant a cfg may name as a replacement (`C <- FALSE`)
fn literal(n: &str) -> Option<R<Value>> {
    match n {
        "TRUE" => Some(Ok(Value::Bool(true))),
        "FALSE" => Some(Ok(Value::Bool(false))),
        "BOOLEAN" => Some(Value::set(vec![Value::Bool(false), Value::Bool(true)])),
        _ => None,
    }
}

/// Whether `n` is an operator of the standard modules a cfg may name as a replacement
fn is_standard_op(n: &str) -> bool {
    crate::compile::builtin(n).is_some()
}

/// Whether `e` itself, apart from the operators it calls, may print, set TLC's registers,
/// read or write a file, start a process or make a model value
fn has_effects(e: &Expr) -> bool {
    if is_effect(e) {
        return true;
    }
    let mut any = false;
    e.each_child(&mut |c| any |= has_effects(c));
    any
}

/// Whether `e` is an operator with an effect [`has_effects`] looks for
fn is_effect(e: &Expr) -> bool {
    match e {
        Expr::Builtin(Bi::Print | Bi::PrintT | Bi::TlcSet, _) => true,
        Expr::Builtin(Bi::Java(op), _) => op.reach() != Reach::Pure,
        _ => false,
    }
}

/// The model values a cfg value names
fn model_names(v: &cfg::Value, out: &mut HashSet<String>) {
    match v {
        cfg::Value::Model(m) => {
            out.insert(m.clone());
        }
        cfg::Value::Set(xs) | cfg::Value::Tuple(xs) => xs.iter().for_each(|x| model_names(x, out)),
        cfg::Value::Int(_) | cfg::Value::Bool(_) | cfg::Value::Str(_) => {}
    }
}

/// Which operators reach an expression `direct` holds of, through the operators they call:
/// with [`is_effect`], those that may print, set TLC's registers, read or write a file,
/// start a process or make a model value, which TLC does at startup for the constant ones
fn op_reaching(ops: &[OpDef], direct: fn(&Expr) -> bool) -> Vec<bool> {
    fn reaches(e: &Expr, eff: &[bool], direct: fn(&Expr) -> bool) -> bool {
        match e {
            e if direct(e) => true,
            Expr::Call(id, _) | Expr::OpRef(id) if eff[*id as usize] => true,
            _ => {
                let mut any = false;
                e.each_child(&mut |c| any = any || reaches(c, eff, direct));
                any
            }
        }
    }
    let mut eff = vec![false; ops.len()];
    loop {
        let mut changed = false;
        for (i, op) in ops.iter().enumerate() {
            if !eff[i] && reaches(&op.body, &eff, direct) {
                eff[i] = true;
                changed = true;
            }
        }
        if !changed {
            return eff;
        }
    }
}

/// Whether TLC holds every record of a spec with its fields in its order of their names,
/// the only order tier 0 holds. TLC keeps a record as it was built until something
/// normalizes it (Print, equality, a set of records, a state), and ToString, the JSON
/// writers, CSVWrite and SVGElemToString print it as it is
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum RecordOrder {
    Interned,
    /// A record literal or a Java operator may build one in another order, as named
    MayDiffer(String),
}

/// Bundled definitions whose records reach no caller as they were built: SVG's shapes pass
/// their literals and `@@` chains to its Merge, which builds a function TLC holds normalized
const MERGED_LITERALS: &[(&str, &str)] = &[
    ("SVG", "Line"),
    ("SVG", "Circle"),
    ("SVG", "Rect"),
    ("SVG", "Text"),
    ("SVG", "Image"),
    ("SVG", "SVGDoc"),
];

/// The [`RecordOrder`] of a spec whose expressions are `all`
fn record_order(all: &[&Expr], interner: &Interner) -> RecordOrder {
    // `seen_whole` is false for a record literal its parent only compares, reads a field
    // of, or gives a Java operator that normalizes it first, so its order never shows
    fn find(e: &Expr, seen_whole: bool, xy_reversed: bool) -> Option<String> {
        let ascending = |xs: &[Expr]| {
            let atoms: Option<Vec<&Atom>> = xs
                .iter()
                .map(|x| match x {
                    Expr::Lit(Value::Str(a)) => Some(a),
                    _ => None,
                })
                .collect();
            atoms.is_some_and(|a| a.windows(2).all(|w| w[0] < w[1]))
        };
        match e {
            Expr::Record(fs) if seen_whole && fs.windows(2).any(|w| w[0].0 >= w[1].0) => {
                let names: Vec<&str> = fs.iter().map(|(a, _)| a.as_str()).collect();
                return Some(format!(
                    "the record [{} |-> ...] written out of that order",
                    names.join(" |-> ..., ")
                ));
            }
            // TLC's f @@ g lists f's fields, then g's others
            Expr::Builtin(Bi::AtAt, _) if seen_whole => {
                return Some("@@, whose record TLC lists with the left side's fields first".into());
            }
            // the Java builds these records in its own order of their fields: CSVRead's
            // in the order of the columns it is given
            Expr::Builtin(Bi::Java(Java::CsvRead), args) if matches!(args.first(), Some(Expr::Tuple(cols)) if ascending(cols)) =>
                {}
            Expr::Builtin(
                Bi::Java(j @ (Java::CsvRead | Java::JsonDeserialize | Java::NdJsonDeserialize)),
                _,
            ) => {
                return Some(format!(
                    "{}, whose records keep the order the Java reads",
                    j.name()
                ));
            }
            Expr::Builtin(Bi::Java(j @ (Java::PointOnLine | Java::NodeOfRingNetwork)), _)
                if xy_reversed =>
            {
                return Some(format!(
                    "{}, whose records the Java builds as [x, y]",
                    j.name()
                ));
            }
            _ => {}
        }
        let consumes = matches!(
            e,
            Expr::Eq(..)
                | Expr::Neq(..)
                | Expr::In(..)
                | Expr::NotIn(..)
                | Expr::Field(..)
                // TLC reads the domains of these normalized
                | Expr::Builtin(Bi::AtAt | Bi::Domain, _)
                | Expr::Builtin(
                    Bi::Java(
                        Java::ChiSquare | Java::CsvWriteRecord | Java::ToCbor | Java::CborSerialize
                    ),
                    _
                )
        );
        let mut found = None;
        e.each_child(&mut |c| {
            if found.is_none() {
                found = find(c, !consumes, xy_reversed);
            }
        });
        found
    }
    let xy_reversed = matches!(
        (interner.get("x"), interner.get("y")),
        (Some(x), Some(y)) if x > y
    );
    all.iter()
        .find_map(|e| find(e, true, xy_reversed))
        .map_or(RecordOrder::Interned, RecordOrder::MayDiffer)
}

/// Which operators reach `TLCGet` or `TLCSet`, whose value TLC computes at each use even at
/// constant level, as it does not keep it at startup. `TLCGetOrDefault` is not one: TLC
/// computes it at startup, where it gives the default, and keeps that
fn op_volatile(ops: &[OpDef]) -> Vec<bool> {
    fn reaches(e: &Expr, vol: &[bool]) -> bool {
        match e {
            Expr::Builtin(Bi::TlcGet | Bi::TlcSet, _) => true,
            Expr::Call(id, _) | Expr::OpRef(id) if vol[*id as usize] => true,
            _ => {
                let mut any = false;
                e.each_child(&mut |c| any = any || reaches(c, vol));
                any
            }
        }
    }
    let mut vol = vec![false; ops.len()];
    loop {
        let mut changed = false;
        for (i, op) in ops.iter().enumerate() {
            if !vol[i] && reaches(&op.body, &vol) {
                vol[i] = true;
                changed = true;
            }
        }
        if !changed {
            return vol;
        }
    }
}

/// Each operator's level, as TLC bounds it with its parameters taken as constants: 0 for a
/// constant, 1 for a state function, 2 for an action, 3 for a temporal formula
pub(crate) fn op_levels(ops: &[OpDef]) -> Vec<u8> {
    let mut levels = vec![0u8; ops.len()];
    // levels only rise, and at most three times per operator
    loop {
        let mut changed = false;
        for (i, op) in ops.iter().enumerate() {
            let l = level_of(&op.body, &levels);
            if l > levels[i] {
                levels[i] = l;
                changed = true;
            }
        }
        if !changed {
            return levels;
        }
    }
}

/// The level of `e`, operators' levels taken from `levels`
pub(crate) fn level_of(e: &Expr, levels: &[u8]) -> u8 {
    let own = match e {
        Expr::Var(_) | Expr::Enabled(_) => 1,
        // TLC's Java for these declares a least level of 1, so a definition reaching one is
        // not computed at startup or kept, but run at each use
        Expr::Builtin(Bi::Java(j), _) if j.reach() == Reach::Runs => 1,
        Expr::Primed(_) | Expr::Prime(_) | Expr::Unchanged(_) => 2,
        Expr::SquareAct(..) | Expr::AngleAct(..) => 2,
        Expr::Temporal(..) => 3,
        Expr::Call(id, _) | Expr::OpRef(id) => levels[*id as usize],
        _ => 0,
    };
    if own == 3 || matches!(e, Expr::Enabled(_)) {
        return own;
    }
    let mut l = own;
    e.each_child(&mut |c| l = l.max(level_of(c, levels)));
    l
}

impl Program {
    /// Whether `e`, in the frames `env`, reads no state: TLC splits an action over a domain
    /// it can evaluate before any state, and names an operator call's action by the call
    /// only when the arguments are such
    pub(crate) fn is_constant(&self, e: &Expr, env: &Env<'_>) -> bool {
        self.konst(e, env, 0, 0)
    }

    fn konst(&self, e: &Expr, env: &Env<'_>, inner: u32, fuel: u32) -> bool {
        if fuel > 256 {
            return false;
        }
        let all = |xs: &[Expr], inner: u32| xs.iter().all(|x| self.konst(x, env, inner, fuel + 1));
        match e {
            Expr::Var(_)
            | Expr::Primed(_)
            | Expr::Prime(_)
            | Expr::Unchanged(_)
            | Expr::Enabled(_)
            | Expr::SquareAct(..)
            | Expr::AngleAct(..)
            | Expr::Temporal(..) => false,
            Expr::Local(s) => s.depth < inner || self.binding_const(env, outer(*s, inner), fuel),
            Expr::CallLocal(s, args) => {
                all(args, inner)
                    && (s.depth < inner || self.closure_const(env, outer(*s, inner), fuel))
            }
            Expr::Call(id, args) => self.ops[*id as usize].constant && all(args, inner),
            Expr::OpRef(id) => self.ops[*id as usize].constant,
            Expr::Lambda(l) => self.konst(&l.body, env, inner + 1, fuel + 1),
            Expr::Let(g, body) => {
                g.defs.iter().all(|d| {
                    let ps = u32::from(!d.params.is_empty());
                    self.konst(&d.body, env, inner + 1 + ps, fuel + 1)
                }) && self.konst(body, env, inner + 1, fuel + 1)
            }
            Expr::Quant(_, bs, body) | Expr::FuncCons(bs, body) | Expr::SetMap(body, bs) => {
                bs.iter().all(|b| self.konst(&b.set, env, inner, fuel + 1))
                    && self.konst(body, env, inner + bs.len() as u32, fuel + 1)
            }
            Expr::Choose(b, body) | Expr::SetFilter(b, body) => {
                self.konst(&b.set, env, inner, fuel + 1)
                    && self.konst(body, env, inner + 1, fuel + 1)
            }
            Expr::Except(f, ups) => {
                self.konst(f, env, inner, fuel + 1)
                    && ups.iter().all(|(path, x)| {
                        path.iter().all(|el| match el {
                            PathEl::Idx(ix) => all(ix, inner),
                            PathEl::Field(_) => true,
                        }) && self.konst(x, env, inner + 1, fuel + 1)
                    })
            }
            _ => {
                let mut ok = true;
                e.each_child(&mut |c| ok = ok && self.konst(c, env, inner, fuel + 1));
                ok
            }
        }
    }

    fn binding_const(&self, env: &Env<'_>, s: Slot, fuel: u32) -> bool {
        let (b, frame) = lookup(env, s);
        match b {
            Binding::Val(_) | Binding::Op(_) => true,
            Binding::Thunk(x, tenv) | Binding::Arg(x, tenv, _) => self.konst(x, tenv, 0, fuel + 1),
            Binding::Let(d, ..) => {
                d.params.is_empty() && self.konst(&d.body, &Some(frame.clone()), 0, fuel + 1)
                    || !d.params.is_empty()
            }
        }
    }

    fn closure_const(&self, env: &Env<'_>, s: Slot, fuel: u32) -> bool {
        let (b, frame) = lookup(env, s);
        match b {
            Binding::Op(Closure::Global(id)) => self.ops[*id as usize].constant,
            Binding::Op(Closure::Lambda(l, lenv)) => self.konst(&l.body, lenv, 1, fuel + 1),
            Binding::Op(Closure::Let(d, f)) => {
                let ps = u32::from(!d.params.is_empty());
                self.konst(&d.body, &Some(f.clone()), ps, fuel + 1)
            }
            Binding::Let(d, ..) => {
                let ps = u32::from(!d.params.is_empty());
                self.konst(&d.body, &Some(frame.clone()), ps, fuel + 1)
            }
            Binding::Val(_) | Binding::Thunk(..) | Binding::Arg(..) => true,
        }
    }
}

/// Slot `s` of an expression `inner` frames deep, as a slot of the frames outside it
fn outer(s: Slot, inner: u32) -> Slot {
    Slot {
        depth: s.depth - inner,
        idx: s.idx,
    }
}
