//! The TLA+ modules warpspec builds in, so specs that extend CommunityModules, TLC's extra
//! modules or the TLAPS proof modules check without `--lib`. The generator (`tla-gpu-gen`)
//! and `warpspec sany` resolve modules through [`library`], so both find the same ones
//!
//! A module is looked up in the spec's directory, then in each library directory, and only
//! then here, so a copy on disk always wins

use std::path::PathBuf;

use warpspec_syntax::Library;

macro_rules! bundle {
    ($($dir:literal / $name:literal),* $(,)?) => {
        &[$(($name, include_str!(concat!($dir, $name, ".tla")))),*]
    };
}

/// (module name, source): CommunityModules at `cbf7a66`, TLC's `TLCExt` and `Randomization`
/// from tla2tools.jar v1.8.0 (`40a7882`), TLC's `Bags` with `EXTENDS TLC`, as tla-mc vendored
/// it, and the TLAPS proof modules from tlapm (`8759f9c`); the proof modules are loaded only so
/// a spec that extends one checks, since no model evaluates them
const SOURCES: &[(&str, &str)] = bundle![
    "" / "Bags",
    "tlapm/" / "TLAPS",
    "tlapm/" / "NaturalsInduction",
    "tlapm/" / "WellFoundedInduction",
    "tlapm/" / "FiniteSetTheorems",
    "tlapm/" / "SequenceTheorems",
    "CommunityModules/" / "SequencesExtTheorems",
    "CommunityModules/" / "FunctionTheorems",
    "tla2tools/" / "TLCExt",
    "tla2tools/" / "Randomization",
    "CommunityModules/" / "BagsExt",
    "CommunityModules/" / "Bitwise",
    "CommunityModules/" / "CBOR",
    "CommunityModules/" / "CSV",
    "CommunityModules/" / "Combinatorics",
    "CommunityModules/" / "DifferentialEquations",
    "CommunityModules/" / "DyadicRationals",
    "CommunityModules/" / "FiniteSetsExt",
    "CommunityModules/" / "Folds",
    "CommunityModules/" / "Functions",
    "CommunityModules/" / "GraphViz",
    "CommunityModules/" / "Graphs",
    "CommunityModules/" / "HTML",
    "CommunityModules/" / "IOUtils",
    "CommunityModules/" / "Json",
    "CommunityModules/" / "Quorum",
    "CommunityModules/" / "Relation",
    "CommunityModules/" / "SVG",
    "CommunityModules/" / "SequencesExt",
    "CommunityModules/" / "ShiViz",
    "CommunityModules/" / "Statistics",
    "CommunityModules/" / "UndirectedGraphs",
    "CommunityModules/" / "VectorClocks",
];

/// Every built-in module, as (name, source)
pub fn all() -> impl Iterator<Item = (&'static str, &'static str)> {
    SOURCES.iter().copied()
}

/// The built-in source of module `name`
pub fn source(name: &str) -> Option<&'static str> {
    SOURCES.iter().find(|(n, _)| *n == name).map(|(_, s)| *s)
}

/// The library a spec's modules resolve through: the spec's own directory, then `dirs` in
/// order, then the built-in modules, then the standard modules
pub fn library(dirs: Vec<PathBuf>) -> Library {
    all().fold(Library::new(dirs), |lib, (name, src)| {
        lib.with_module(name, src)
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn every_bundled_module_names_itself() {
        for (name, src) in SOURCES {
            // the name follows MODULE, possibly with the dashes right after it
            let named = src
                .lines()
                .find_map(|l| l.split_once("MODULE "))
                .map(|(_, rest)| {
                    rest.trim_start()
                        .split(|c: char| !(c.is_alphanumeric() || c == '_'))
                        .next()
                        .unwrap_or_default()
                });
            assert_eq!(named, Some(*name));
        }
    }
}
