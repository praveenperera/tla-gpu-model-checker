//! A lowered safety model as a file holds it: the generator writes the module it lowered the
//! model to C from beside that C (`model.lir`), and the CPU JIT loads it rather than parsing the
//! generated Rust again, which took most of a small spec's check
//!
//! The file names the IR it holds by [`format`], a hash of the source that defines the IR's
//! types, so a file another build of this crate wrote reads only when its IR is this one's; a
//! reader that gets an error lowers the Rust model instead

use serde::{Deserialize, Serialize};

use crate::ir::{Const, Func, Liveness, Meta, Module};

/// The source the IR's types are defined in, which `format` hashes
const IR_SOURCE: &str = include_str!("ir.rs");

/// What names this build's IR: FNV-1a over the IR's source, as 16 hex digits
pub fn format() -> String {
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    for b in IR_SOURCE.bytes() {
        h ^= u64::from(b);
        h = h.wrapping_mul(0x0100_0000_01b3);
    }
    format!("{h:016x}")
}

#[derive(Serialize)]
struct Out<'a> {
    format: String,
    consts: &'a [Const],
    funcs: &'a [Func],
    meta: &'a Meta,
}

#[derive(Deserialize)]
struct In {
    format: String,
    consts: Vec<Const>,
    funcs: Vec<Func>,
    meta: Meta,
}

/// The file's text for `module`, or `None` for a module with a liveness pass, which the file
/// does not hold: only safety models run on the backends that read it
pub fn to_string(module: &Module) -> Option<String> {
    if module.live != Liveness::Off {
        return None;
    }
    let out = Out {
        format: format(),
        consts: &module.consts,
        funcs: &module.funcs,
        meta: &module.meta,
    };
    serde_json::to_string(&out).ok()
}

/// The module a file's `text` holds, or why it cannot be read: another build's IR, or text
/// that is not such a file
pub fn from_str(text: &str) -> Result<Module, String> {
    let wire: In =
        serde_json::from_str(text).map_err(|e| format!("read the lowered model: {e}"))?;
    if wire.format != format() {
        return Err(format!(
            "the lowered model is of IR {}, and this build reads IR {}",
            wire.format,
            format()
        ));
    }
    Ok(Module {
        consts: wire.consts,
        funcs: wire.funcs,
        meta: wire.meta,
        live: Liveness::Off,
    })
}
