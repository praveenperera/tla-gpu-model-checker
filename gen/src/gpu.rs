//! What keeps a model off the GPU backends: the blockers the lowering finds, made specific
//! with what only the generator knows (which state variable a wide value is, which PROPERTIES
//! need the liveness pass) and where the spec declares them

use warpspec_lir::gpu::{Blocker, Kind, SubjectKind};

use crate::Model;
use crate::locate::Source;
use crate::ty::{Lay, Ty, seq_fit};

/// One blocker for each PROPERTY that needs the liveness pass, which no GPU driver runs
pub fn liveness(model: &Model, src: Option<&Source>) -> Vec<Blocker> {
    let mut out: Vec<Blocker> = model
        .live_properties
        .iter()
        .map(|n| {
            Blocker::new(
                Kind::Liveness,
                format!(
                    "PROPERTY {n} needs the liveness pass, which runs on the CPU only"
                ),
                "rerun with --skip-liveness to check safety on the GPU, leaving the liveness PROPERTIES unchecked",
            )
            .about(SubjectKind::Property, n)
            .at(src.and_then(|s| s.definition(n)))
        })
        .collect();
    if out.is_empty() && model.live.on() {
        out.push(Blocker::new(
            Kind::Liveness,
            "the cfg's PROPERTIES need the liveness pass, which runs on the CPU only",
            "rerun with --skip-liveness to check safety on the GPU, leaving the liveness PROPERTIES unchecked",
        ));
    }
    out
}

/// The blockers for `backend` behind the lowering's blocker `b`: a wide integer becomes one
/// blocker per state variable that packs wider than the backend's integers, named and with
/// the length bound that would fit it
pub fn lowering(backend: &str, b: Blocker, model: &Model, src: Option<&Source>) -> Vec<Blocker> {
    let Kind::WideInteger { limit, .. } = b.kind else {
        return vec![b];
    };
    let mut wide = Vec::new();
    for (name, lay) in &model.layout.vars {
        wides(lay, name, &mut |path, ty, bits| {
            wide.push(wide_var(backend, limit, name, path, ty, bits, src))
        });
    }
    // a 128-bit value the layout does not explain is still the lowering's to report
    if wide.is_empty() { vec![b] } else { wide }
}

/// Calls `f` with the path, type and width of every wide sequence under `lay`
fn wides(lay: &Lay, path: &str, f: &mut impl FnMut(&str, &Ty, u32)) {
    match lay {
        Lay::Wide(lo, hi, t) => f(path, t, lo.width + hi.width),
        Lay::Rec(fs) => fs
            .iter()
            .for_each(|(n, l)| wides(l, &format!("{path}.{n}"), f)),
        Lay::Fun(kv) => kv
            .iter()
            .for_each(|(k, l)| wides(l, &format!("{path}[{k}]"), f)),
        Lay::Leaf(..) | Lay::Set(..) => {}
    }
}

fn wide_var(
    backend: &str,
    limit: u32,
    name: &str,
    path: &str,
    ty: &Ty,
    bits: u32,
    src: Option<&Source>,
) -> Blocker {
    let (ew, cap) = match ty {
        Ty::Seq { elem, cap, .. } => (elem.width().unwrap_or(64), *cap),
        _ => (64, None),
    };
    let what = match cap {
        Some(c) => format!("a sequence of up to {c} elements packed into {bits} bits"),
        None => format!("a sequence packed into {bits} bits"),
    };
    let reason = if path == name {
        format!("variable `{name}` is {what}, and {backend}'s integers hold at most {limit}")
    } else {
        format!(
            "variable `{name}`: `{path}` is {what}, and {backend}'s integers hold at most {limit}"
        )
    };
    let fit = seq_fit(ew, limit);
    let hint = if fit > 0 {
        format!(
            "if `{path}` never holds more than {fit} elements, say so with `Len({path}) <= {fit}` in an invariant such as TypeOK, so it packs into {limit} bits"
        )
    } else {
        format!(
            "its {ew}-bit elements leave no room for a length in {limit} bits: narrow their range in an invariant such as TypeOK"
        )
    };
    Blocker::new(Kind::WideInteger { bits, limit }, reason, hint)
        .about(SubjectKind::Variable, name)
        .at(src.and_then(|s| s.variable(name)))
}
