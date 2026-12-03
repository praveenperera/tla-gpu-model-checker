//! The visited set's insert rate with nothing else in the kernel: the floor a BFS level's
//! probes cannot beat. Inserts `total` keys drawn from `universe` distinct ones, `per` a
//! thread, into a table of 2^k slots
//!
//! cargo run --release -p warpspec-metal --example probe -- [k] [universe] [total] [per] [group]

#[cfg(target_os = "macos")]
fn main() -> eyre::Result<()> {
    use warpspec_metal::runtime::{Arg, Gpu};
    use warpspec_metal::{KERNELS, PRELUDE};

    let arg = |i: usize, d: u64| -> u64 {
        std::env::args()
            .nth(i)
            .map(|s| s.parse().expect("a number"))
            .unwrap_or(d)
    };
    let k = arg(1, 29);
    let universe = arg(2, 248_006_200);
    let total = arg(3, 2_696_907_118);
    let per = arg(4, 1);
    let group = arg(5, 256) as usize;

    // a model with no successors, so the BFS kernels compile around ws_insert
    let dummy = r#"
constant bool CHECK_DEADLOCK = false;
template <typename S> inline uint successors(thread const State& s, thread S& sink) { return 0; }
inline uint invariants_hold(thread const State& s) { return 0; }
inline ulong fingerprint(thread const State& s) { return s[0]; }
"#;
    let micro = r#"
inline ulong probe_mix(ulong x) {
    x ^= x >> 33; x *= 0xff51afd7ed558ccdul; x ^= x >> 33; x *= 0xc4ceb9fe1a85ec53ul; x ^= x >> 33;
    return x;
}
// a.x first insert index, a.y universe, a.z k, a.w inserts a thread; n inserts in all
kernel void probe_insert(
    device atomic_uint* table [[buffer(0)]],
    device atomic_uint* added [[buffer(1)]],
    constant ulong4& a [[buffer(2)]],
    constant ulong& n [[buffer(3)]],
    uint tid [[thread_position_in_grid]])
{
    uint add = 0;
    for (ulong j = 0; j < a.w; j++) {
        ulong i = a.x + ulong(tid) * a.w + j;
        if (i < n) {
            ulong key = probe_mix((i % a.y) * 0x9e3779b97f4a7c15ul + 1);
            add += ws_insert(table, uint(a.z), key) == 1 ? 1u : 0u;
        }
    }
    uint s = simd_sum(add);
    if (simd_is_first()) {
        atomic_fetch_add_explicit(added, s, memory_order_relaxed);
    }
}
"#;
    let src = format!("#define WS_W 1\n{PRELUDE}\n{dummy}\n{KERNELS}\n{micro}");
    let gpu = Gpu::new()?;
    let lib = gpu.compile(&src)?;
    let probe = gpu.kernel(&lib, "probe_insert")?;
    let zero = gpu.kernel(&lib, "ws_zero")?;

    for run in 0..3 {
        let table = gpu.buffer(usize::try_from(8u64 << k)?, "table")?;
        let added = gpu.buffer(4, "added")?;
        let blocks = (table.bytes / 16) as u64;
        let mut b = gpu.batch()?;
        b.dispatch(
            &zero,
            &[Arg::Buf(&table), Arg::Bytes(&blocks.to_ne_bytes())],
            blocks,
            1024,
        );
        b.finish()?;
        // SAFETY: nothing is queued
        unsafe { added.slice_mut::<u32>(1)[0] = 0 };

        let chunk = (1u64 << 28) * per;
        let mut gpu_s = 0.0;
        let wall = std::time::Instant::now();
        let mut first = 0;
        while first < total {
            let a = [first, universe, k, per];
            let bytes: Vec<u8> = a.iter().flat_map(|v| v.to_ne_bytes()).collect();
            let threads = (total - first).min(chunk).div_ceil(per);
            let mut b = gpu.batch()?;
            b.dispatch(
                &probe,
                &[
                    Arg::Buf(&table),
                    Arg::Buf(&added),
                    Arg::Bytes(&bytes),
                    Arg::Bytes(&total.to_ne_bytes()),
                ],
                threads,
                group,
            );
            gpu_s += b.finish()?.gpu_s;
            first += chunk;
        }
        // SAFETY: every command buffer finished
        let got = unsafe { added.slice::<u32>(1)[0] };
        println!(
            "{{\"run\": {run}, \"k\": {k}, \"per\": {per}, \"group\": {group}, \"added\": {got}, \"gpu_s\": {gpu_s:.4}, \"wall_s\": {:.4}, \"inserts_per_s\": {:.3e}}}",
            wall.elapsed().as_secs_f64(),
            total as f64 / gpu_s
        );
    }
    Ok(())
}

#[cfg(not(target_os = "macos"))]
fn main() {}
