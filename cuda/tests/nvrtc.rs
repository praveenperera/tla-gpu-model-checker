//! NVRTC compiles the BFS program, prelude.cuh and bfs.cuh around a small model, to PTX and
//! to a CUBIN; skipped with a note where no NVRTC is installed. Nothing here calls the CUDA
//! driver

use warpspec_cuda::driver::Image;
use warpspec_cuda::nvrtc::{Nvrtc, NvrtcError};
use warpspec_cuda::{Model, ModelMeta};

/// Two counters that each step up to 3, the shape of the generator's CUDA output
const TOY: &str = r#"
WS_CONST bool CHECK_DEADLOCK = true;

template <typename S> WS_FN ws_u32 successors(const State& s, S& sink) {
    ws_u32 n = 0;
    for (ws_u32 i = 0; i < 2; i++) {
        sink.generated();
        if (s[i] < 3) {
            State t = s;
            t[i] = ws_wadd(t[i], (ws_u64)1);
            sink.emit(t);
            n++;
        }
    }
    return n;
}

WS_FN ws_u32 invariants_hold(const State& s) { return s[0] + s[1] <= 6 ? 0u : 1u; }

WS_FN ws_u64 fingerprint(const State& s) {
    ws_u64 h = 0x9e3779b97f4a7c15ull;
    for (ws_u32 i = 0; i < WS_W; i++) {
        h = (h ^ s[i]) * 0xff51afd7ed558ccdull;
        h ^= h >> 33;
    }
    return h == 0 ? 1 : h;
}
"#;

const KERNELS: [&str; 5] = [
    "ws_seed",
    "ws_expand",
    "ws_fingerprints",
    "ws_filter",
    "ws_vinsert",
];

fn nvrtc() -> Option<Nvrtc> {
    match Nvrtc::load() {
        Ok(n) => Some(n),
        Err(e @ NvrtcError::Missing(_)) => {
            eprintln!("skipped: {e}");
            None
        }
        Err(e) => panic!("{e}"),
    }
}

fn options(arch: &str) -> Vec<String> {
    [
        "-std=c++17",
        "--device-int128",
        &format!("--gpu-architecture={arch}"),
    ]
    .map(String::from)
    .to_vec()
}

fn toy() -> Model {
    Model {
        meta: ModelMeta {
            name: "toy".into(),
            words: 2,
            init: vec![0, 0],
            init_generated: 1,
            check_deadlock: true,
            invariant_names: vec!["Bounded".into()],
            inv_eval_error: 0,
            inv_overflow: 0,
            live: false,
            symmetry: false,
        },
        cu: TOY.into(),
    }
}

fn assert_no_calls(ptx: &str) {
    let calls: Vec<&str> = ptx
        .lines()
        .map(str::trim)
        .filter(|l| l.starts_with("call"))
        .collect();
    assert!(
        calls.is_empty(),
        "the PTX calls out instead of inlining: {calls:?}"
    );
}

#[test]
fn compiles_a_bare_kernel_to_ptx_and_cubin() {
    let Some(nvrtc) = nvrtc() else { return };
    let src = r#"extern "C" __global__ void bump(unsigned long long* p) { p[threadIdx.x] += 1; }"#;

    let virt = nvrtc
        .compile(src, "bump.cu", &options("compute_120"))
        .unwrap();
    assert!(virt.ptx.as_deref().unwrap().contains(".entry bump("));
    assert!(
        virt.cubin.is_none(),
        "a virtual architecture yields no CUBIN"
    );

    let real = nvrtc.compile(src, "bump.cu", &options("sm_120")).unwrap();
    assert!(real.cubin.as_deref().unwrap().starts_with(b"\x7fELF"));
}

#[test]
fn compiles_the_bfs_program_around_a_model() {
    let Some(nvrtc) = nvrtc() else { return };
    let src = toy().source();

    let compiled = nvrtc
        .compile(&src, "toy.cu", &options("compute_120"))
        .unwrap_or_else(|e| panic!("NVRTC {:?} at {}: {e}", nvrtc.version, nvrtc.path));
    let ptx = compiled.ptx.expect("a virtual architecture yields PTX");
    for k in KERNELS {
        assert!(
            ptx.contains(&format!(".entry {k}(")),
            "no kernel {k} in the PTX"
        );
    }
    assert_no_calls(&ptx);

    let compiled = nvrtc.compile(&src, "toy.cu", &options("sm_120")).unwrap();
    let cubin = compiled.cubin.expect("a real architecture yields a CUBIN");
    assert!(cubin.starts_with(b"\x7fELF"));
    // the driver's image check accepts what NVRTC makes, without calling the driver
    Image::cubin(&cubin).unwrap();
    for k in KERNELS {
        // the ELF's string table names each kernel
        assert!(
            cubin
                .windows(k.len() + 1)
                .any(|w| w[..k.len()] == *k.as_bytes() && w[k.len()] == 0)
        );
    }
}

#[test]
fn reports_the_log_when_the_model_does_not_compile() {
    let Some(nvrtc) = nvrtc() else { return };
    let mut model = toy();
    model.cu = model.cu.replace("return n;", "return m;");
    match nvrtc.compile(&model.source(), "broken.cu", &options("compute_120")) {
        Err(NvrtcError::Compile { log }) => assert!(log.contains("\"m\""), "{log}"),
        Err(e) => panic!("{e}"),
        Ok(_) => panic!("a model using an undefined name compiled"),
    }
}

#[test]
fn compiles_a_64_bit_model_without_128_bit_integers() {
    let Some(nvrtc) = nvrtc() else { return };
    // the options on Windows, where NVRTC refuses --device-int128 for want of MSVC support
    let opts: Vec<String> = options("sm_120")
        .into_iter()
        .filter(|o| o != "--device-int128")
        .collect();
    let compiled = nvrtc
        .compile(&toy().source(), "toy.cu", &opts)
        .unwrap_or_else(|e| panic!("{e}"));
    let ptx = compiled.ptx.expect("PTX");
    for k in KERNELS {
        assert!(ptx.contains(&format!(".entry {k}(")), "no kernel {k}");
    }
}
