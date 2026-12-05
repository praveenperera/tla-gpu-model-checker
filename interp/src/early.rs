//! Deciding the CONSTRAINT while a successor is still being assigned
//!
//! TLC computes every successor of a state, counts it, and only then asks the CONSTRAINT,
//! conjunct by conjunct in order, whether to keep it; a pruned successor is still counted and
//! has its invariants checked. So an action cannot stop early on a branch the CONSTRAINT will
//! prune without changing what TLC counts, checks, prints or reports. What can be done early
//! is the asking: a conjunct that reads only variables already assigned has one value for
//! every successor the branch completes to, so the enumeration evaluates it once there
//! rather than once per successor, and each successor takes its verdict. An error that
//! conjunct raises is kept and raised for each successor in the place TLC raises it, after the
//! action is done and the conjuncts before it held; a branch that completes to no successor
//! never raises it, as TLC never evaluates it there.
//!
//! Only a conjunct whose value is the same wherever it is evaluated is asked early: one that
//! reaches no print, register, level, clock or randomness, and no operator that interns a new
//! string, which would rank strings TLC interns later differently. The conjuncts are asked in
//! order, so the first that cannot be asked early ends the early asking

use std::collections::BTreeSet;

use crate::error::Fault;
use crate::eval::{Ctx, Machine, St};
use crate::ir::{Bi, Expr, OpDef, OpId};
use crate::load::Program;
use crate::value::Value;

/// One conjunct of the cfg's CONSTRAINTs, in the order TLC asks them
pub(crate) struct Conjunct {
    pub at: ConjunctAt,
    /// The variables it reads, when it may be asked before the successor is complete
    pub early: Option<Vec<u32>>,
}

/// Where a conjunct's expression is: the call of the `j`th CONSTRAINT, or conjunct `k` of
/// the conjunction that is a CONSTRAINT's whole body, which evaluating the call evaluates in
/// turn with no frame
#[derive(Clone, Copy)]
pub(crate) enum ConjunctAt {
    Whole(usize),
    Part(OpId, usize),
}

impl ConjunctAt {
    /// The conjunct's expression
    pub fn expr(self, prog: &Program) -> &Expr {
        match self {
            ConjunctAt::Whole(j) => &prog.constraints[j],
            ConjunctAt::Part(id, k) => match &prog.ops[id as usize].body {
                Expr::And(xs) => &xs[k],
                _ => unreachable!("a split constraint's body is a conjunction"),
            },
        }
    }
}

/// What a branch of the enumeration knows of its successors' CONSTRAINT
#[derive(Clone, Debug, Default)]
pub(crate) struct Known {
    /// How many conjuncts, in order, hold
    pub held: usize,
    /// The conjunct after those, when it was asked: false, or the error it raised
    pub decided: Option<Decided>,
}

impl Known {
    /// Nothing asked yet
    pub const NONE: Known = Known {
        held: 0,
        decided: None,
    };
}

/// Asks, in order, each conjunct after those `known` holds that may be asked early and reads
/// only variables `next` assigns, until one does not hold or the next cannot be asked yet
pub(crate) fn ask<'p>(m: &Machine<'p>, next: &[Option<Value>], known: &mut Known) {
    let prog: &'p Program = m.prog;
    while known.decided.is_none() {
        let Some(Conjunct {
            at,
            early: Some(vars),
        }) = prog.conjuncts.get(known.held)
        else {
            return;
        };
        if !vars.iter().all(|&i| next[i as usize].is_some()) {
            return;
        }
        match m.bool(at.expr(prog), &None, &Ctx::succ(None, St::Partial(next))) {
            Ok(true) => known.held += 1,
            Ok(false) => known.decided = Some(Decided::False),
            Err(f @ (Fault::Eval(_) | Fault::Assert(_))) => {
                known.decided = Some(Decided::Failed(f))
            }
            // a limit, the stack's depth here, or a construct the interpreter declines: it
            // is asked again later, at the latest where TLC asks it
            Err(Fault::Unsupported(_)) => return,
        }
    }
}

/// The verdict of the first conjunct that does not hold
#[derive(Clone, Debug)]
pub(crate) enum Decided {
    False,
    Failed(Fault),
}

/// Whether a builtin's value or effect is the same wherever it is evaluated
pub(crate) fn pure(bi: Bi) -> bool {
    match bi {
        // prints, registers, the level, the clock and randomness
        Bi::Print
        | Bi::PrintT
        | Bi::TlcGet
        | Bi::TlcSet
        | Bi::JavaTime
        | Bi::RandomElement
        | Bi::Any => false,
        // operators that may intern a new string, which ranks the strings interned after it
        Bi::ToString | Bi::Concat | Bi::Tail | Bi::SubSeq => false,
        // the Java operators, by what they do beyond their value
        Bi::Java(j) => j.same_everywhere(),
        Bi::Plus
        | Bi::Minus
        | Bi::Times
        | Bi::Div
        | Bi::Mod
        | Bi::Pow
        | Bi::Lt
        | Bi::Gt
        | Bi::Le
        | Bi::Ge
        | Bi::Range
        | Bi::Neg
        | Bi::Nat
        | Bi::IntSet
        | Bi::Real
        | Bi::Union
        | Bi::Intersect
        | Bi::SetMinus
        | Bi::Subseteq
        | Bi::Subset
        | Bi::BigUnion
        | Bi::Domain
        | Bi::Boolean
        | Bi::Strings
        | Bi::Seq
        | Bi::Len
        | Bi::Append
        | Bi::Head
        | Bi::SelectSeq
        | Bi::IsFiniteSet
        | Bi::Cardinality
        | Bi::Assert
        | Bi::ColonGt
        | Bi::AtAt
        | Bi::Permutations
        | Bi::SortSeq
        | Bi::TlcEval
        | Bi::MapThenFoldSet => true,
    }
}

/// What an expression reads, through the operators it calls
#[derive(Clone, Debug, PartialEq, Eq)]
struct Reads {
    /// The variables, or None for every one (ENABLED, a prime)
    vars: Option<BTreeSet<u32>>,
    pure: bool,
}

impl Reads {
    const NONE: Reads = Reads {
        vars: Some(BTreeSet::new()),
        pure: true,
    };

    fn join(&mut self, o: &Reads) {
        self.pure &= o.pure;
        match (&mut self.vars, &o.vars) {
            (Some(a), Some(b)) => a.extend(b.iter().copied()),
            (a, _) => *a = None,
        }
    }
}

fn reads(e: &Expr, ops: &[Reads]) -> Reads {
    let mut r = match e {
        Expr::Var(i) => Reads {
            vars: Some(BTreeSet::from([*i])),
            pure: true,
        },
        Expr::Primed(_) | Expr::Prime(_) | Expr::Enabled(_) | Expr::Unchanged(_) => Reads {
            vars: None,
            pure: true,
        },
        Expr::SquareAct(..) | Expr::AngleAct(..) | Expr::Temporal(..) => Reads {
            vars: None,
            pure: false,
        },
        Expr::Builtin(bi, _) => Reads {
            vars: Some(BTreeSet::new()),
            pure: pure(*bi),
        },
        Expr::Call(id, _) | Expr::OpRef(id) => ops[*id as usize].clone(),
        _ => Reads::NONE,
    };
    // ENABLED reads every variable whatever its action names
    if !matches!(e, Expr::Enabled(_)) {
        e.each_child(&mut |c| r.join(&reads(c, ops)));
    }
    r
}

/// What each operator reads, through the ones it calls
fn op_reads(ops: &[OpDef]) -> Vec<Reads> {
    let mut out = vec![Reads::NONE; ops.len()];
    // the sets only grow, and purity only falls, so this reaches a fixed point
    loop {
        let mut changed = false;
        for (i, op) in ops.iter().enumerate() {
            let r = reads(&op.body, &out);
            if r != out[i] {
                let mut j = out[i].clone();
                j.join(&r);
                if j != out[i] {
                    out[i] = j;
                    changed = true;
                }
            }
        }
        if !changed {
            return out;
        }
    }
}

/// The cfg's CONSTRAINTs `constraints`, each a call of a definition, split into their
/// conjuncts in TLC's order, each marked with what it reads when it may be asked early
pub(crate) fn conjuncts(ops: &[OpDef], constraints: &[Expr]) -> Vec<Conjunct> {
    let all = op_reads(ops);
    let mut out = Vec::new();
    for (j, c) in constraints.iter().enumerate() {
        let Expr::Call(id, args) = c else {
            unreachable!("a CONSTRAINT is a call of the definition the cfg names")
        };
        debug_assert!(args.is_empty());
        let op = &ops[*id as usize];
        let early = |e: &Expr| {
            let r = reads(e, &all);
            r.vars.filter(|_| r.pure).map(|v| v.into_iter().collect())
        };
        match &op.body {
            // a kept definition is computed once, so it is asked whole
            Expr::And(xs) if !op.kept && op.params.is_empty() => {
                for (k, x) in xs.iter().enumerate() {
                    out.push(Conjunct {
                        at: ConjunctAt::Part(*id, k),
                        early: early(x),
                    });
                }
            }
            _ => out.push(Conjunct {
                at: ConjunctAt::Whole(j),
                early: early(c),
            }),
        }
    }
    out
}
