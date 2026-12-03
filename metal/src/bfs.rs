//! The breadth-first search on the GPU: one dispatch per level, double-buffered frontiers and
//! the two-word visited set of msl/bfs.metal, the same level structure as the CUDA driver
//! (host/src/generated.rs)

use std::time::Instant;

use eyre::{Result, bail};
use serde_json::{Value, json};

use std::collections::VecDeque;

use crate::runtime::{Arg, Batch, Buffer, Gpu, InFlight};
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
    /// Print each level's size and time on stderr, which takes one command buffer a level
    pub levels: bool,
    /// Levels encoded in one command buffer; the GPU stops the search itself, so levels past
    /// the last cost an empty dispatch each
    pub batch: u32,
}

/// Fewest table slots: the slot-relative key encoding needs the probe window of 2^16 slots to
/// cover at most 2^30 values of a key's top half
pub const MIN_SLOTS_LOG2: u32 = 18;
/// Levels a command buffer holds by default
pub const BATCH: u32 = 16;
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
/// Words of the level control buffer (msl/bfs.metal `CTL_*`): the states in the next
/// level, whether the search stopped, the depth and the widest level
const CTL_WORDS: usize = 4;
const CTL_N: usize = 0;
const CTL_STOPPED: usize = 1;
const CTL_DEPTH: usize = 2;
const CTL_WIDEST: usize = 3;

/// The bytes of a plain value, for `setBytes`
fn bytes_of<T: Copy>(v: &T) -> &[u8] {
    // SAFETY: T is plain data the caller passes by value to a kernel
    unsafe { std::slice::from_raw_parts((v as *const T).cast(), size_of::<T>()) }
}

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
    let step = gpu.kernel(&lib, "ws_step")?;
    let zero = gpu.kernel(&lib, "ws_zero")?;
    let compile_s = t_compile.elapsed().as_secs_f64();
    let group = opts.group.min(expand.max_threads()).min(seed.max_threads());

    let t_setup = Instant::now();
    let slots = 1u64 << opts.slots_log2;
    let table = gpu.buffer(usize::try_from(slots * 8)?, "visited set")?;
    // level L expands frontier[L % 2] into frontier[(L + 1) % 2]; the seed is level 0
    let front = [
        gpu.buffer(state_bytes(opts.frontier, w)?, "frontier")?,
        gpu.buffer(state_bytes(opts.frontier, w)?, "frontier")?,
    ];
    let next_len = gpu.buffer(4, "frontier length")?;
    let stats = gpu.buffer(STATS_WORDS * 4, "stats")?;
    let ctl = gpu.buffer(CTL_WORDS * 4, "level control")?;
    let grid = gpu.buffer(12, "dispatch grid")?;
    // the search depends on a clear table, so it is cleared explicitly rather than trusting
    // a new buffer's contents
    let blocks = (table.bytes / 16) as u64;
    let mut b = gpu.batch()?;
    b.dispatch(
        &zero,
        &[Arg::Buf(&table), Arg::Bytes(bytes_of(&blocks))],
        blocks,
        zero.max_threads().min(1024),
    );
    b.finish()?;
    // SAFETY: the clear finished and nothing else is queued
    unsafe {
        front[0]
            .slice_mut::<u64>(model.meta.init.len())
            .copy_from_slice(&model.meta.init);
    }
    let setup_s = t_setup.elapsed().as_secs_f64();

    let args = Args {
        n: n_init,
        next_cap: opts.frontier,
        k: opts.slots_log2,
        pad: 0,
    };
    let group_u32 = u32::try_from(group)?;
    let level_args = |level: u64| {
        let (cur, next) = (
            &front[(level % 2) as usize],
            &front[((level + 1) % 2) as usize],
        );
        [
            Arg::Buf(cur),
            Arg::Buf(next),
            Arg::Buf(&next_len),
            Arg::Buf(&table),
            Arg::Buf(&stats),
            Arg::Bytes(args.bytes()),
            Arg::Buf(&ctl),
        ]
    };
    let step_args = [
        Arg::Buf(&next_len),
        Arg::Buf(&stats),
        Arg::Buf(&ctl),
        Arg::Buf(&grid),
        Arg::Bytes(bytes_of(&group_u32)),
    ];
    // levels first..first + count, each an expand sized by the step before it
    let encode = |b: &mut Batch, first: u64, count: u64| {
        for level in first..first + count {
            b.dispatch_indirect(&expand, &level_args(level), &grid, 0, group);
            b.dispatch(&step, &step_args, 1, 1);
        }
    };
    let stopped = || {
        // SAFETY: an aligned u32 the GPU only ever moves from 0 to 1; a stale 0 queues one
        // more batch of empty levels
        unsafe { std::ptr::read_volatile(ctl.ptr::<u32>().add(CTL_STOPPED)) != 0 }
    };

    let start = Instant::now();
    let mut gpu_s = 0.0;
    let mut per_level = Vec::new();
    let per_batch = if opts.levels {
        1
    } else {
        u64::from(opts.batch.max(1))
    };
    let mut b = gpu.batch()?;
    b.dispatch(&seed, &level_args(0)[..6], n_init, group);
    b.dispatch(&step, &step_args, 1, 1);
    encode(&mut b, 1, per_batch);
    let mut queued: VecDeque<InFlight> = VecDeque::from([b.commit()]);
    let mut next_level = 1 + per_batch;
    // two command buffers in flight, so the GPU never waits for the host between batches
    while let Some(front_cb) = queued.pop_front() {
        let t_level = Instant::now();
        gpu_s += front_cb.wait()?.gpu_s;
        if opts.levels {
            // SAFETY: the only queued command buffer just finished
            let c = unsafe { ctl.slice::<u32>(CTL_WORDS) };
            let ms = t_level.elapsed().as_secs_f64() * 1e3;
            eprintln!("level {} states {} ms {:.3}", c[CTL_DEPTH], c[CTL_N], ms);
            per_level.push(json!([c[CTL_DEPTH], c[CTL_N], ms]));
        }
        if stopped() {
            continue;
        }
        let depth = if opts.levels { 1 } else { 2 };
        while queued.len() < depth {
            let mut b = gpu.batch()?;
            encode(&mut b, next_level, per_batch);
            next_level += per_batch;
            queued.push_back(b.commit());
        }
    }

    // SAFETY: every command buffer finished
    let c = unsafe { ctl.slice::<u32>(CTL_WORDS) };
    let st = read_stats(&stats);
    let tot = Totals {
        distinct: st.added,
        gen_all: st.gen_all + model.meta.init_generated,
        gen_in: st.gen_in,
        depth: u64::from(c[CTL_DEPTH]),
        widest: u64::from(c[CTL_WIDEST]),
    };
    let stop = (st.err != 0).then_some(Stop {
        err: st.err,
        inv: st.inv,
    });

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
