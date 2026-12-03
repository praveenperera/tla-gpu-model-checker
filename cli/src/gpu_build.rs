//! Compiling one generated model's kernels to PTX with cuda-oxide, for `--gpu` runs only: a
//! CPU run never reaches this module, and the GPU build compiles nothing but the model
//!
//! The kernels crate builds without its `builtin-models` feature, so the hand-written
//! EWD998/LamportMutex kernels, the benchmark kernels and model/gen stay out, and the model's
//! `gen_kernels!` entry names no `expand_inline` ablation kernel, which `warpspec` never runs

use std::path::Path;
use std::process::Command;

use crate::backend::{GpuToolchain, OXIDE_TOOLCHAIN};
use crate::outcome::{Stop, StopKind};
use crate::runner::{BuildPlan, MODEL_NAME, run_build};
use crate::runtime::{self, Tree};

/// A copy of the runtime tree for one GPU model, with kernels/ listing only that model and
/// its PTX at the path host/ embeds
pub fn tree(plan: &BuildPlan, tc: &GpuToolchain, model: &Path) -> Result<Tree, Stop> {
    let io =
        |what: &str, e: color_eyre::Report| Stop::new(StopKind::Build, format!("{what}: {e:#}"));
    let dir = plan.model_dir.join("gpu-src");
    let _ = std::fs::remove_dir_all(&dir);
    let tree = runtime::write_into(&dir).map_err(|e| io("write the GPU sources", e))?;
    std::fs::write(tree.kernels_dir().join("src/models.rs"), models_rs(model)?)
        .map_err(|e| io("write kernels/src/models.rs", e.into()))?;

    if plan.progress {
        eprintln!(
            "warpspec: building {} PTX for {} with cuda-oxide (minutes for a large model)",
            tc.arch, tc.device
        );
    }
    let ptx_tmp = plan.model_dir.join("ptx-out");
    let _ = std::fs::remove_dir_all(&ptx_tmp);
    std::fs::create_dir_all(&ptx_tmp).map_err(|e| io("create the PTX directory", e.into()))?;
    let mut cmd = Command::new("cargo");
    let mut path = vec![tc.cuda_home.join("bin")];
    if let Some(home) = &tc.cargo_home {
        cmd.env("CARGO_HOME", home);
        path.push(home.join("bin"));
    }
    path.extend(
        std::env::var_os("PATH")
            .map(|p| std::env::split_paths(&p).collect::<Vec<_>>())
            .unwrap_or_default(),
    );
    let llvm = |tool: &str| tc.llc.with_file_name(tool);
    // every model's kernels share one target and build dir per arch, so cuda-oxide's device
    // crates build once; a build-dir in cargo's config keyed on the workspace path would
    // otherwise rebuild them for each model's fresh gpu-src
    let target = plan.cache.root.join("target-oxide").join(&tc.arch);
    cmd.arg(format!("+{OXIDE_TOOLCHAIN}"))
        .args(["oxide", "build", "--arch", &tc.arch])
        .current_dir(tree.kernels_dir())
        .env(
            "PATH",
            std::env::join_paths(path)
                .map_err(|e| Stop::new(StopKind::Build, format!("PATH: {e}")))?,
        )
        .env("CARGO_TARGET_DIR", &target)
        .env("CARGO_BUILD_BUILD_DIR", &target)
        // a rustc wrapper such as sccache answers a rebuild of the same model from its cache,
        // skipping the cuda-oxide backend, so no PTX is written; empty values override the
        // wrapper a cargo config names
        .env("RUSTC_WRAPPER", "")
        .env("CARGO_BUILD_RUSTC_WRAPPER", "")
        .env("CUDA_OXIDE_PTX_DIR", &ptx_tmp)
        .env("CUDA_OXIDE_LLC", &tc.llc)
        .env("CUDA_OXIDE_OPT", llvm("opt"))
        .env("CUDA_OXIDE_LLVM_LINK", llvm("llvm-link"))
        .env(
            "CUDA_OXIDE_LIBDEVICE",
            tc.cuda_home.join("nvvm/libdevice/libdevice.10.bc"),
        )
        .env("CUDA_HOME", &tc.cuda_home);
    for var in ["RUSTUP_TOOLCHAIN", "CARGO", "RUSTC"] {
        cmd.env_remove(var);
    }
    if std::env::var_os("LIBCLANG_PATH").is_none() {
        cmd.env("LIBCLANG_PATH", "/usr/lib/llvm-21/lib");
    }
    run_build(cmd, "building the GPU kernels")?;

    let ptx = std::fs::read_dir(&ptx_tmp)
        .ok()
        .and_then(|rd| {
            rd.filter_map(Result::ok)
                .map(|e| e.path())
                .find(|p| p.extension().is_some_and(|x| x == "ptx"))
        })
        .ok_or_else(|| Stop::new(StopKind::Build, "cargo-oxide wrote no PTX"))?;
    let text = std::fs::read_to_string(&ptx).map_err(|e| io("read the PTX", e.into()))?;
    // cargo xtask build ptx refuses PTX with a call: the kernels are built to inline everything
    if text.lines().any(|l| l.trim_start().starts_with("call")) {
        return Err(Stop::new(
            StopKind::Build,
            "the model's PTX contains a call, which the kernels do not support",
        ));
    }
    // host/ embeds kernels/ptx/tla_gpu.sm_120.ptx; PTX for another arch goes in its place
    let dest = tree.kernels_dir().join("ptx/tla_gpu.sm_120.ptx");
    std::fs::create_dir_all(dest.parent().expect("ptx/ has a parent"))
        .map_err(|e| io("create kernels/ptx", e.into()))?;
    std::fs::write(&dest, text).map_err(|e| io("write the PTX", e.into()))?;
    let _ = std::fs::remove_dir_all(&ptx_tmp);
    Ok(tree)
}

/// kernels/src/models.rs listing the one model at `model`, with the kernels the GPU driver
/// loads (seed, expand, filter, vinsert)
fn models_rs(model: &Path) -> Result<String, Stop> {
    let path = model
        .to_str()
        .ok_or_else(|| Stop::new(StopKind::Build, "the model path is not UTF-8"))?;
    let m = MODEL_NAME;
    Ok(format!(
        "// written by warpspec check\ngen_kernels! {{\n    {m} => {path:?}: {m}_seed, {m}_expand, {m}_filter, {m}_vinsert;\n}}\n"
    ))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn models_list_names_only_the_model_and_no_ablation_kernel() {
        assert_eq!(
            models_rs(Path::new("/c/models/k/model.rs")).expect("a UTF-8 path"),
            "// written by warpspec check\ngen_kernels! {\n    user_spec => \"/c/models/k/model.rs\": user_spec_seed, user_spec_expand, user_spec_filter, user_spec_vinsert;\n}\n"
        );
    }

    #[test]
    fn embedded_kernels_crate_includes_the_models_list_and_gates_the_rest() {
        let file = |rel: &str| {
            runtime::FILES
                .iter()
                .find(|(p, _)| *p == rel)
                .map(|(_, c)| *c)
                .unwrap_or_else(|| panic!("build.rs embeds {rel}"))
        };
        let lib = file("kernels/src/lib.rs");
        assert!(lib.trim_end().ends_with("include!(\"models.rs\");"));
        // what models.rs replaces holds no models of its own
        assert!(
            !file("kernels/src/models.rs")
                .lines()
                .any(|l| l.starts_with("gen_kernels!"))
        );
        // the hand-written models and model/gen compile only with builtin-models, which this
        // build never passes
        for gated in [
            "mod ewd998;",
            "mod lamport;",
            "pub unsafe fn fp_insert_random(",
            "gen_kernels! {\n    ewd998_n3 =>",
        ] {
            let at = lib
                .find(gated)
                .unwrap_or_else(|| panic!("lib.rs has {gated}"));
            let before = &lib[..at];
            let item_start = before
                .rfind("\n\n")
                .expect("an item boundary before each gated item");
            assert!(
                before[item_start..].contains("#[cfg(feature = \"builtin-models\")]"),
                "{gated} is not behind builtin-models"
            );
        }
        assert!(
            file("kernels/Cargo.toml").contains("\nbuiltin-models = []\n")
                && !file("kernels/Cargo.toml").contains("default =")
        );
    }
}
