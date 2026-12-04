//! Checks one spec with the interpreter alone: `cargo run -p warpspec-interp --example tier0
//! -- Spec.tla [Spec.cfg] [--lib DIR]...`, printing the verdict, the counts and any trace

use std::path::PathBuf;

use warpspec_interp::{Limits, Options, check};

fn main() {
    let mut args = std::env::args().skip(1);
    let mut files = Vec::new();
    let mut opts = Options::default();
    while let Some(a) = args.next() {
        if a == "--lib" {
            opts.libs.extend(args.next().map(PathBuf::from));
        } else {
            files.push(PathBuf::from(a));
        }
    }
    let Some(spec) = files.first().cloned() else {
        eprintln!("usage: tier0 Spec.tla [Spec.cfg] [--lib DIR]...");
        std::process::exit(2);
    };
    let cfg = files
        .get(1)
        .cloned()
        .unwrap_or_else(|| spec.with_extension("cfg"));
    match check(&spec, &cfg, &opts, Limits::default()) {
        Ok(r) => {
            for p in &r.prints {
                println!("print: {}", p.join("  "));
            }
            println!("{:?}", r.verdict);
            println!(
                "init {} distinct {} generated {} depth {} widest {} in {:.3} ms",
                r.stats.init,
                r.stats.distinct,
                r.stats.generated,
                r.stats.depth,
                r.stats.widest_level,
                r.stats.seconds * 1e3
            );
            if let Some(t) = r.trace {
                println!("{}", t.text);
            }
        }
        Err(e) => {
            println!("{e:?}");
            std::process::exit(1);
        }
    }
}
