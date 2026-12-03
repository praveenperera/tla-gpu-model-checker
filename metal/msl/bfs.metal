// The BFS kernels, compiled after the prelude and the model. The model provides
//
//   constant bool CHECK_DEADLOCK;
//   template <typename S> uint successors(thread const State& s, thread S& sink);
//   uint invariants_hold(thread const State& s);   // 0, or the code of the first that fails
//   ulong fingerprint(thread const State& s);
//
// and `successors` calls sink.generated(), sink.emit(t) and sink.overflow(), the Sink of the
// Rust models. One thread expands one frontier state
//
// Visited set: a power-of-two table of 2^k slots, each two write-once uints (hi, lo) that
// start at 0. Apple GPUs have no 64-bit compare-and-swap, so a 64-bit fingerprint is split
// over two 32-bit CAS targets, neither of which may be 0. The slot index fixes the top k bits
// of the key up to the probe window, so `hi` stores the top half relative to the slot, which
// is never 0 and leaves bit 31 free for the low half's bit 0; `lo` stores the other 31 bits
// with bit 31 set. Inserting CASes hi from 0, then lo from 0, and decides only from each
// word's permanent value, so every thread holding a key stops at the same slot and exactly
// one of them wins its lo: no spinning, no fences

constant uint MAX_PROBE = 1u << 16;

constant uint ERR_INVARIANT = 1;
constant uint ERR_FRONTIER_FULL = 2;
constant uint ERR_ENCODING = 4;
constant uint ERR_TABLE_FULL = 8;
constant uint ERR_DEADLOCK = 16;

// stats words: generated (lo, hi), generated in model (lo, hi), added (lo, hi), error bits,
// max of (0xffffffff - failed invariant code)
constant uint ST_GEN_ALL = 0;
constant uint ST_GEN_IN = 2;
constant uint ST_ADDED = 4;
constant uint ST_ERR = 6;
constant uint ST_INV = 7;

/// A dispatch's scalar arguments
struct Args {
    ulong n;         // states in `cur`
    ulong next_cap;  // states `next` holds
    uint k;          // log2 of the table's slots
    uint pad;
};

/// 0 = the key was present, 1 = this call added it, 2 = the probe window is full
inline uint ws_insert(device atomic_uint* t, uint k, ulong fp) {
    ulong mask = (1ul << k) - 1ul;
    ulong i = fp >> (64u - k);
    uint sh = 32u - k;
    uint hi32 = uint(fp >> 32);
    uint lo32 = uint(fp);
    uint lw = (lo32 >> 1) | 0x80000000u;
    uint low = (lo32 & 1u) << 31;
    // hi32 relative to slot i at distance d from home: ((P - 1 - d) << sh) + (hi32's low sh
    // bits) + 1, in 1 ..= P << sh <= 2^30 for k >= 18
    uint enc = ((MAX_PROBE - 1u) << sh) + (hi32 & ((1u << sh) - 1u)) + 1u;
    uint step = 1u << sh;
    for (uint d = 0; d < MAX_PROBE; d++) {
        uint hw = enc | low;
        device atomic_uint* ph = t + 2 * i;
        uint cur = atomic_load_explicit(ph, memory_order_relaxed);
        while (cur == 0) {
            uint e = 0;
            if (atomic_compare_exchange_weak_explicit(ph, &e, hw, memory_order_relaxed, memory_order_relaxed)) {
                cur = hw;
            } else {
                cur = e;
            }
        }
        if (cur == hw) {
            device atomic_uint* pl = ph + 1;
            uint cl = atomic_load_explicit(pl, memory_order_relaxed);
            while (cl == 0) {
                uint e = 0;
                if (atomic_compare_exchange_weak_explicit(pl, &e, lw, memory_order_relaxed, memory_order_relaxed)) {
                    return 1;
                }
                cl = e;
            }
            if (cl == lw) {
                return 0;
            }
        }
        i = (i + 1) & mask;
        enc -= step;
    }
    return 2;
}

/// A 64-bit counter kept as two uints: an add that wraps the low word carries into the high
inline void ws_add64(device atomic_uint* p, uint v) {
    if (v != 0) {
        uint old = atomic_fetch_add_explicit(p, v, memory_order_relaxed);
        if (old + v < old) {
            atomic_fetch_add_explicit(p + 1, 1u, memory_order_relaxed);
        }
    }
}

/// The single emit site: insert the fingerprint, and on a new state check the invariants and
/// append it to the next frontier
struct DevSink {
    device atomic_uint* table;
    device ulong* next;
    device atomic_uint* next_len;
    ulong next_cap;
    uint k;
    uint gen_all;
    uint gen_in;
    uint added;
    uint err;
    // the lowest nonzero invariant code this thread saw
    uint inv;

    void generated() {
        gen_all += 1;
    }

    void overflow() {
        err |= ERR_ENCODING;
    }

    void emit(thread const State& s) {
        gen_in += 1;
        uint r = ws_insert(table, k, fingerprint(s));
        if (r == 2) {
            err |= ERR_TABLE_FULL;
            return;
        }
        if (r == 0) {
            return;
        }
        added += 1;
        uint c = invariants_hold(s);
        if (c != 0) {
            err |= ERR_INVARIANT;
            inv = inv == 0 ? c : min(inv, c);
        }
        uint at = atomic_fetch_add_explicit(next_len, 1u, memory_order_relaxed);
        if (ulong(at) < next_cap) {
            ws_store(next + ulong(at) * WS_W, s);
        } else {
            err |= ERR_FRONTIER_FULL;
        }
    }
};

/// SIMD-reduces a thread's counters and adds them into `stats` from one lane; every thread of
/// the SIMD group must reach this
inline void ws_flush(device atomic_uint* stats, thread const DevSink& s) {
    uint a = simd_sum(s.gen_all);
    uint b = simd_sum(s.gen_in);
    uint c = simd_sum(s.added);
    uint e = simd_or(s.err);
    uint m = simd_max(s.inv == 0 ? 0u : 0xffffffffu - s.inv);
    if (simd_is_first()) {
        ws_add64(stats + ST_GEN_ALL, a);
        ws_add64(stats + ST_GEN_IN, b);
        ws_add64(stats + ST_ADDED, c);
        if (e != 0) {
            atomic_fetch_or_explicit(stats + ST_ERR, e, memory_order_relaxed);
        }
        if (m != 0) {
            atomic_fetch_max_explicit(stats + ST_INV, m, memory_order_relaxed);
        }
    }
}

inline DevSink ws_sink(device atomic_uint* table, device ulong* next, device atomic_uint* next_len, constant Args& a) {
    DevSink s;
    s.table = table;
    s.next = next;
    s.next_len = next_len;
    s.next_cap = a.next_cap;
    s.k = a.k;
    s.gen_all = 0;
    s.gen_in = 0;
    s.added = 0;
    s.err = 0;
    s.inv = 0;
    return s;
}

/// Inserts the initial states in `cur` and appends the new ones to `next`
kernel void ws_seed(
    device const ulong* cur [[buffer(0)]],
    device ulong* next [[buffer(1)]],
    device atomic_uint* next_len [[buffer(2)]],
    device atomic_uint* table [[buffer(3)]],
    device atomic_uint* stats [[buffer(4)]],
    constant Args& a [[buffer(5)]],
    uint tid [[thread_position_in_grid]])
{
    DevSink sink = ws_sink(table, next, next_len, a);
    if (ulong(tid) < a.n) {
        State s = ws_load(cur + ulong(tid) * WS_W);
        sink.emit(s);
    }
    ws_flush(stats, sink);
}

// the control words ws_step keeps between levels: the states in `cur`, whether the search
// has stopped, and the depth and widest level so far
constant uint CTL_N = 0;
constant uint CTL_STOPPED = 1;
constant uint CTL_DEPTH = 2;
constant uint CTL_WIDEST = 3;

/// Expands every state of `cur` (one BFS level, `ctl[CTL_N]` states) into `next`
kernel void ws_expand(
    device const ulong* cur [[buffer(0)]],
    device ulong* next [[buffer(1)]],
    device atomic_uint* next_len [[buffer(2)]],
    device atomic_uint* table [[buffer(3)]],
    device atomic_uint* stats [[buffer(4)]],
    constant Args& a [[buffer(5)]],
    device const uint* ctl [[buffer(6)]],
    uint tid [[thread_position_in_grid]])
{
    DevSink sink = ws_sink(table, next, next_len, a);
    if (tid < ctl[CTL_N]) {
        State s = ws_load(cur + ulong(tid) * WS_W);
        if (successors(s, sink) == 0 && CHECK_DEADLOCK) {
            sink.err |= ERR_DEADLOCK;
        }
    }
    ws_flush(stats, sink);
}

/// Between two levels, on one thread: takes the level `next_len` counted as the next one's
/// `cur`, unless an error or an empty level stopped the search, and writes the threadgroups
/// the next ws_expand dispatches, 0 once stopped. The host's level loop, moved to the GPU so
/// that one command buffer can hold many levels
kernel void ws_step(
    device atomic_uint* next_len [[buffer(0)]],
    device atomic_uint* stats [[buffer(1)]],
    device uint* ctl [[buffer(2)]],
    device uint* grid [[buffer(3)]],
    constant uint& group [[buffer(4)]],
    uint tid [[thread_position_in_grid]])
{
    if (tid != 0) {
        return;
    }
    uint n = atomic_load_explicit(next_len, memory_order_relaxed);
    uint err = atomic_load_explicit(stats + ST_ERR, memory_order_relaxed);
    if (ctl[CTL_STOPPED] != 0 || err != 0 || n == 0) {
        ctl[CTL_STOPPED] = 1;
        ctl[CTL_N] = 0;
        grid[0] = 0;
    } else {
        ctl[CTL_N] = n;
        ctl[CTL_DEPTH] += 1;
        ctl[CTL_WIDEST] = max(ctl[CTL_WIDEST], n);
        grid[0] = (n + group - 1) / group;
    }
    grid[1] = 1;
    grid[2] = 1;
    atomic_store_explicit(next_len, 0u, memory_order_relaxed);
}

/// Clears `n` 16-byte blocks: the table is cleared on the GPU, which is faster than the host
/// and leaves its pages mapped for the GPU before the search starts
kernel void ws_zero(
    device uint4* p [[buffer(0)]],
    constant ulong& n [[buffer(1)]],
    uint tid [[thread_position_in_grid]])
{
    if (ulong(tid) < n) {
        p[tid] = uint4(0u);
    }
}
