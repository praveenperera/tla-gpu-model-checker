//! `.wscode` files: a model's compiled code written to bytes, read back and loaded searches
//! exactly as the code compiled in-process does, and a file of another key, a cut-short one or a
//! corrupted one is refused rather than run

use std::path::{Path, PathBuf};

use warpspec_cranelift::bfs::{self, Counts};
use warpspec_cranelift::wscode::Artifact;
use warpspec_cranelift::{LiveImage, ModelImage, StateBuf};

fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("..")
}

fn module(name: &str) -> warpspec_lir::ir::Module {
    let src = std::fs::read_to_string(root().join(format!("model/gen/{name}.rs")))
        .expect("read the model");
    warpspec_lir::rust::lower_checking_pruned(&src).unwrap_or_else(|e| panic!("{name}: {e}"))
}

/// The model compiled, written out and read back
fn round_trip(name: &str) -> (Artifact, Artifact) {
    let m = module(name);
    let built = Artifact {
        model: ModelImage::compile(&m, false).expect("compile"),
        live: LiveImage::compile(&m).expect("compile the liveness atoms"),
    };
    let bytes = built.encode(b"key");
    let read = Artifact::decode(&bytes, b"key").expect("read back");
    (built, read)
}

#[test]
fn a_loaded_file_searches_as_the_compiled_model() {
    let (built, read) = round_trip("ewd998big_n2");
    assert_eq!(built, read);
    let fresh = built.model.load(None).expect("load");
    let loaded = read.model.load(None).expect("load the file");
    let want = Counts {
        distinct: 16_354,
        generated: 83_308,
        depth: 35,
        stop: None,
    };
    assert_eq!(bfs::search(&fresh), want);
    assert_eq!(bfs::search(&loaded), want);
    // the same entry points on the same state
    let init = &loaded.meta().init[..loaded.words()];
    let (mut a, mut b) = (StateBuf::new(loaded.words()), StateBuf::new(loaded.words()));
    assert_eq!(
        fresh.successors(init, &mut a),
        loaded.successors(init, &mut b)
    );
    assert_eq!(a.words(), b.words());
    assert_eq!(fresh.fingerprint(init), loaded.fingerprint(init));
}

#[test]
fn liveness_atoms_survive_the_file() {
    let (built, read) = round_trip("live_counter");
    let (Some(b), Some(r)) = (built.live, read.live) else {
        panic!("live_counter has a liveness pass");
    };
    let (b, r) = (b.load().expect("load"), r.load().expect("load the file"));
    assert_eq!(
        (b.state_words(), b.step_words()),
        (r.state_words(), r.step_words())
    );
    let model = read.model.load(None).expect("load");
    let words = model.words();
    let s = &model.meta().init[..words];
    let (mut x, mut y) = (vec![0; b.state_words()], vec![0; r.state_words()]);
    assert_eq!(b.live_state(s, true, &mut x), r.live_state(s, true, &mut y));
    assert_eq!(x, y);
    let mut out = StateBuf::new(words);
    model.successors(s, &mut out);
    let t = out.states().next().expect("a successor");
    let (mut x, mut y) = (vec![0; b.step_words()], vec![0; r.step_words()]);
    assert_eq!(
        b.live_step(s, t, true, &mut x),
        r.live_step(s, t, true, &mut y)
    );
    assert_eq!(x, y);
}

#[test]
fn another_key_a_short_file_and_a_flipped_bit_are_refused() {
    let m = module("trace_diehard");
    let a = Artifact {
        model: ModelImage::compile(&m, false).expect("compile"),
        live: None,
    };
    let bytes = a.encode(b"key");
    assert!(Artifact::decode(&bytes, b"other").is_err());
    assert!(Artifact::decode(&bytes[..bytes.len() - 1], b"key").is_err());
    for at in [12, bytes.len() / 2, bytes.len() - 1] {
        let mut bad = bytes.clone();
        bad[at] ^= 0x10;
        assert!(Artifact::decode(&bad, b"key").is_err(), "a flip at {at}");
    }
    assert_eq!(Artifact::decode(&bytes, b"key").expect("intact"), a);
}
