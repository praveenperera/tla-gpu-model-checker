//! The order `x \in S` and `x' \in S` assign a union in
//!
//! TLC builds `a \cup b` as a set value only when an operand is one: a set written out or
//! mapped, or an interval (`SetEnumValue`, `IntervalValue`; Tool.java `OPCODE_cup` asks the
//! first such operand to add the other). Otherwise it keeps a `SetCupValue`, which enumerates
//! its first operand and then its second, giving a member of both twice. Init's `x \in S` and
//! Next's `x' \in S` assign in that order, so the successors, the generated count and the
//! first failure follow it, where `\E`, `\A` and `CHOOSE` take the union sorted. A union whose
//! operands may hold a set TLC keeps unbuilt, which the interpreter cannot tell from a built
//! one (a variable, a function or record set, `SUBSET`), or a kept definition whose value TLC
//! may have built since, is refused

use crate::error::{Fault, R};
use crate::eval::{Binding, Ctx, Env, Machine, lookup};
use crate::ir::{Bi, Expr};
use crate::load::Program;
use crate::value::Value;

/// What TLC makes of a set expression, as far as `x' \in` enumerates it
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Class {
    /// A set value, enumerated sorted
    Built,
    /// A product of set values, unbuilt, enumerated sorted with no repeats
    Product,
    /// A union TLC keeps unbuilt, or a product once its set-value operand is empty
    Cup,
    /// Not known
    Unknown,
}

/// How deep definitions are followed
const FUEL: u32 = 16;

fn class(prog: &Program, e: &Expr, fuel: u32) -> Class {
    match e {
        Expr::SetEnum(_) | Expr::SetMap(..) | Expr::Builtin(Bi::Range, _) => Class::Built,
        // a cfg value, which TLC reads as a set written out
        Expr::Lit(Value::Set(_)) => Class::Built,
        Expr::Builtin(Bi::Union, xs) if xs.len() == 2 => {
            match (class(prog, &xs[0], fuel), class(prog, &xs[1], fuel)) {
                (Class::Unknown, _) | (_, Class::Unknown) => Class::Unknown,
                (Class::Built, Class::Built) => Class::Built,
                _ => Class::Cup,
            }
        }
        Expr::Product(xs) if xs.iter().all(|x| class(prog, x, fuel) == Class::Built) => {
            Class::Product
        }
        Expr::Call(id, args) if args.is_empty() && fuel > 0 => {
            let op = &prog.ops[*id as usize];
            match class(prog, &op.body, fuel - 1) {
                // a kept value may have been built since by whatever else read it
                Class::Cup if op.kept => Class::Unknown,
                c => c,
            }
        }
        _ => Class::Unknown,
    }
}

/// The members of `set`, the expression `x \in set` or `x' \in set` assigns, in the order TLC
/// assigns them, when it is a union TLC keeps unbuilt; None for any other set, which TLC
/// assigns sorted
pub(crate) fn members<'p>(
    m: &Machine<'p>,
    set: &'p Expr,
    env: &Env<'p>,
    cx: &Ctx,
) -> R<Option<Vec<Value>>> {
    let prog: &'p Program = m.prog;
    if let Expr::Local(s) = set {
        return match lookup(env, *s) {
            (Binding::Let(d, ..), _)
                if d.params.is_empty()
                    && is_union(prog, &d.body, FUEL)
                    && class(prog, &d.body, FUEL) != Class::Built =>
            {
                Err(unknown())
            }
            _ => Ok(None),
        };
    }
    match class(prog, set, FUEL) {
        Class::Cup => list(m, set, env, cx, FUEL).map(Some),
        Class::Unknown if is_union(prog, set, FUEL) => Err(unknown()),
        _ => Ok(None),
    }
}

/// Whether `e` is a union, through the definitions that name it
fn is_union(prog: &Program, e: &Expr, fuel: u32) -> bool {
    match e {
        Expr::Builtin(Bi::Union, _) => true,
        Expr::Call(id, args) if args.is_empty() && fuel > 0 => {
            is_union(prog, &prog.ops[*id as usize].body, fuel - 1)
        }
        _ => false,
    }
}

fn unknown() -> Fault {
    Fault::unsupported(
        "x' \\in a union whose operands may be sets TLC keeps unbuilt, which it assigns in \
         their own order, a member of both twice",
    )
}

/// The members of `e`, of class Built, Product or Cup, in the order TLC enumerates them
fn list<'p>(m: &Machine<'p>, e: &'p Expr, env: &Env<'p>, cx: &Ctx, fuel: u32) -> R<Vec<Value>> {
    let prog: &'p Program = m.prog;
    match e {
        Expr::Builtin(Bi::Union, xs) if class(prog, e, fuel) == Class::Cup => {
            // TLC evaluates both operands, then asks the first that is a set value to add
            // the other: it gives the other alone when it is empty, else a lazy union with
            // itself first
            let a = list(m, &xs[0], env, cx, fuel)?;
            let b = list(m, &xs[1], env, cx, fuel)?;
            let swap = class(prog, &xs[0], fuel) != Class::Built
                && class(prog, &xs[1], fuel) == Class::Built;
            let (mut first, second) = if swap { (b, a) } else { (a, b) };
            first.extend(second);
            Ok(first)
        }
        Expr::Call(id, args) if args.is_empty() && fuel > 0 => {
            let op = &prog.ops[*id as usize];
            if class(prog, &op.body, fuel - 1) == Class::Cup && !op.kept {
                list(m, &op.body, &None, cx, fuel - 1)
            } else {
                sorted(m, e, env, cx)
            }
        }
        _ => sorted(m, e, env, cx),
    }
}

fn sorted<'p>(m: &Machine<'p>, e: &'p Expr, env: &Env<'p>, cx: &Ctx) -> R<Vec<Value>> {
    Ok(crate::eval::set_members(&m.eval(e, env, cx)?)?.to_vec())
}
