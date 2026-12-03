//! The breadth-first search on the GPU: one dispatch per level, double-buffered frontiers and
//! the two-word visited set of msl/bfs.metal, the same level structure as the CUDA driver
//! (host/src/generated.rs)

use std::time::Instant;

use eyre::{Result, bail};
use serde_json::{Value, json};

use crate::runtime::{Arg, Buffer, Gpu, Kernel};
use crate::{Model, Stop};

/// How to size and run a search
#[derive(Clone, Debug)]
pub struct Options {
    /// The visited set holds 2^slots_log2 fingerprints of 8 bytes
    pub slots_log2: u32,
    /// States each of the two frontier buffers holds
    pub frontier: u64,
    /// Threads per threadgroup
    pub group: usize,
    /// Print each level's size and time on stderr
    pub levels: bool,
}

/// Fewest table slots: the slot-relative key encoding needs the probe window of 2^16 slots to
/// cover at most 2^30 values of a key's top half
pub const MIN_SLOTS_LOG2: u32 = 18;
pub const MAX_SLOTS_LOG2: u32 = 32;

/// Error bits of the kernels' stats word, the CUDA kernels' codes
pub const ERR_INVARIANT: u64 = 1;
pub const ERR_FRONTIER_FULL: u64 = 2;
pub const ERR_ENCODING: u64 = 4;
pub const ERR_TABLE_FULL: u64 = 8;
pub const ERR_DEADLOCK: u64 = 16;
pub const ERR_SET_FULL: u64 = 32;

/// The counts TLC reports
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Totals {
    pub distinct: u64,
    /// Every successor Next generated, plus Init's states, TLC's "states generated"
    pub gen_all: u64,
    /// Successors that satisfied the CONSTRAINT
    pub gen_in: u64,
    pub depth: u64,
    pub widest: u64,
}

/// A finished search: its counts and timings, and why it stopped early, if it did
#[derive(Debug)]
pub struct Outcome {
    pub totals: Totals,
    pub device: String,
    /// Search time, from the seed dispatch to the last level's result
    pub seconds: f64,
    /// MSL compile and pipeline creation
    pub compile_s: f64,
    /// Buffer allocation and clearing
    pub setup_s: f64,
    /// GPU time summed over every command buffer
    pub gpu_s: f64,
    /// `[depth, states, ms]` per level when `levels` was asked for
    pub per_level: Vec<Value>,
    pub stop: Option<Stop>,
    pub opts: Options,
}

/// Scalar arguments, laid out as msl/bfs.metal's `Args`
#[repr(C)]
#[derive(Clone, Copy)]
struct Args {
    n: u64,
    next_cap: u64,
    k: u32,
    pad: u32,
}

impl Args {
    fn bytes(&self) -> &[u8] {
        // SAFETY: Args is repr(C) plain data with no padding bytes beyond `pad`
        unsafe { std::slice::from_raw_parts((self as *const Self).cast(), size_of::<Self>()) }
    }
}

/// Words of the stats buffer: three 64-bit counters as uint pairs, error bits, invariant key
const STATS_WORDS: usize = 8;

/// The counters a run's stats buffer holds
#[derive(Clone, Copy, Debug, Default)]
struct Stats {
    gen_all: u64,
    gen_in: u64,
    added: u64,
    err: u64,
    inv: u32,
}

fn read_stats(b: &Buffer) -> Stats {
    // SAFETY: called only between command buffers
    let w = unsafe { b.slice::<u32>(STATS_WORDS) };
    let pair = |i: usize| u64::from(w[i]) | (u64::from(w[i + 1]) << 32);
    Stats {
        gen_all: pair(0),
        gen_in: pair(2),
        added: pair(4),
        err: u64::from(w[6]),
        inv: if w[7] == 0 { 0 } else { u32::MAX - w[7] },
    }
}

/// Checked byte size of `n` states of `words` words
fn state_bytes(n: u64, words: usize) -> Result<usize> {
    usize::try_from(n)
        .ok()
        .and_then(|n| n.checked_mul(words))
        .and_then(|w| w.checked_mul(8))
        .ok_or_else(|| eyre::eyre!("a buffer of {n} states of {words} words doesn't fit in memory"))
}

/// Compiles `model` and searches its state space
pub fn run(model: &Model, opts: &Options) -> Result<Outcome> {
    if !(MIN_SLOTS_LOG2..=MAX_SLOTS_LOG2).contains(&opts.slots_log2) {
        bail!(
            "the Metal visited set needs 2^{MIN_SLOTS_LOG2} to 2^{MAX_SLOTS_LOG2} slots, not 2^{}",
            opts.slots_log2
        );
    }
    let w = model.meta.words;
    let n_init = model.init_states() as u64;
    if n_init > opts.frontier {
        bail!("frontier smaller than Init");
    }
    if opts.frontier > u64::from(u32::MAX) {
        bail!(
            "the Metal frontier holds at most 2^32 - 1 states, not {}",
            opts.frontier
        );
    }

    let gpu = Gpu::new()?;
    let t_compile = Instant::now();
    let lib = gpu.compile(&model.source())?;
    let seed = gpu.kernel(&lib, "ws_seed")?;
    let expand = gpu.kernel(&lib, "ws_expand")?;
    let compile_s = t_compile.elapsed().as_secs_f64();
    let group = opts.group.min(expand.max_threads()).min(seed.max_threads());

    let t_setup = Instant::now();
    let slots = 1u64 << opts.slots_log2;
    let table = gpu.buffer(usize::try_from(slots * 8)?, "visited set")?;
    let mut cur = gpu.buffer(state_bytes(opts.frontier, w)?, "frontier")?;
    let mut next = gpu.buffer(state_bytes(opts.frontier, w)?, "frontier")?;
    let next_len = gpu.buffer(4, "frontier length")?;
    let stats = gpu.buffer(STATS_WORDS * 4, "stats")?;
    // SAFETY: nothing is queued yet; new shared buffers are zeroed by Metal but the table is
    // cleared explicitly, since the search depends on it
    unsafe {
        std::ptr::write_bytes(table.ptr::<u8>(), 0, table.bytes);
        cur.slice_mut::<u64>(model.meta.init.len())
            .copy_from_slice(&model.meta.init);
    }
    let setup_s = t_setup.elapsed().as_secs_f64();

    let start = Instant::now();
    let mut gpu_s = 0.0;
    let level = |k: &Kernel, cur: &Buffer, next: &Buffer, n: u64| -> Result<f64> {
        let args = Args {
            n,
            next_cap: opts.frontier,
            k: opts.slots_log2,
            pad: 0,
        };
        let mut b = gpu.batch()?;
        b.dispatch(
            k,
            &[
                Arg::Buf(cur),
                Arg::Buf(next),
                Arg::Buf(&next_len),
                Arg::Buf(&table),
                Arg::Buf(&stats),
                Arg::Bytes(args.bytes()),
            ],
            n,
            group,
        );
        Ok(b.finish()?.gpu_s)
    };
    gpu_s += level(&seed, &cur, &next, n_init)?;

    let mut tot = Totals::default();
    let mut per_level = Vec::new();
    let stop = loop {
        // SAFETY: the last command buffer finished
        let n_cur = u64::from(unsafe { next_len.slice::<u32>(1)[0] });
        let st = read_stats(&stats);
        tot.gen_all = st.gen_all + model.meta.init_generated;
        tot.gen_in = st.gen_in;
        tot.distinct = st.added;
        if st.err != 0 {
            break Some(Stop {
                err: st.err,
                inv: st.inv,
            });
        }
        if n_cur > opts.frontier {
            bail!("frontier overflow: {n_cur} > {}", opts.frontier);
        }
        if n_cur == 0 {
            break None;
        }

        tot.depth += 1;
        tot.widest = tot.widest.max(n_cur);
        std::mem::swap(&mut cur, &mut next);
        // SAFETY: no command is queued
        unsafe { next_len.slice_mut::<u32>(1)[0] = 0 };
        let t_level = Instant::now();
        gpu_s += level(&expand, &cur, &next, n_cur)?;
        if opts.levels {
            let ms = t_level.elapsed().as_secs_f64() * 1e3;
            eprintln!("level {} states {} ms {:.3}", tot.depth, n_cur, ms);
            per_level.push(json!([tot.depth, n_cur, ms]));
        }
    };

    Ok(Outcome {
        totals: tot,
        device: gpu.name(),
        seconds: start.elapsed().as_secs_f64(),
        compile_s,
        setup_s,
        gpu_s,
        per_level,
        stop,
        opts: Options {
            group,
            ..opts.clone()
        },
    })
}
