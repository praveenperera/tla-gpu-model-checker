//! The modules TLC builds in beyond the standard ones, as tla-gpu-gen bundles them: Bags,
//! TLC's TLCExt and Randomization, the CommunityModules and the TLAPS proof modules. A
//! module in the spec's directory or a `--lib` directory wins over these

macro_rules! bundle {
    ($($dir:literal / $name:literal),* $(,)?) => {
        &[$(($name, include_str!(concat!("../../gen/modules/", $dir, $name, ".tla")))),*]
    };
}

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

/// Every bundled module's name and text
pub fn all() -> impl Iterator<Item = (&'static str, &'static str)> {
    SOURCES.iter().copied()
}

/// The bundled text of module `name`, if it is bundled
pub fn source(name: &str) -> Option<&'static str> {
    SOURCES
        .iter()
        .find(|(n, _)| *n == name)
        .map(|&(_, src)| src)
}

/// The operators TLC computes in Java from I/O, randomness, the trace or its own value order,
/// or otherwise than their definition (IsABag is FALSE for a value that is no function,
/// where its definition fails on `DOMAIN`), which the interpreter does not reproduce, by
/// module
const REFUSED: &[(&str, &[&str])] = &[
    ("Bags", &["IsABag"]),
    (
        "TLCExt",
        &[
            "AssertError",
            "TLCGetOrDefault",
            "TLCGetAndSet",
            "Trace",
            "CounterExample",
            "ToTrace",
            "TLCModelValue",
            "TLCDefer",
            "TLCCache",
            "PickSuccessor",
            "TLCFP",
            "TLCEvalDefinition",
            "TLCNoOp",
        ],
    ),
    (
        "Randomization",
        &[
            "RandomSubset",
            "RandomSetOfSubsets",
            "TestRandomSetOfSubsets",
            "RandomSubsetSet",
            "RandomSetOfSubsetsSet",
        ],
    ),
    (
        "IOUtils",
        &[
            "IOSerialize",
            "IODeserialize",
            "Serialize",
            "Deserialize",
            "IOExec",
            "IOEnvExec",
            "IOExecTemplate",
            "IOEnvExecTemplate",
            "IOEnv",
            "atoi",
            "zeroPadN",
        ],
    ),
    (
        "CSV",
        &["CSVWrite", "CSVWriteRecord", "CSVRead", "CSVRecords"],
    ),
    (
        "Json",
        &[
            "ToJson",
            "ToJsonArray",
            "ToJsonObject",
            "JsonSerialize",
            "JsonDeserialize",
            "ndJsonSerialize",
            "ndJsonDeserialize",
        ],
    ),
    (
        "CBOR",
        &["ToCBOR", "FromCBOR", "CBORSerialize", "CBORDeserialize"],
    ),
    ("Statistics", &["ChiSquare"]),
    (
        "SVG",
        &[
            "NodeOfRingNetwork",
            "NodesOfDirectedMultiGraph",
            "PointOnLine",
            "SVGElemToString",
            "SVGSerialize",
        ],
    ),
    ("GraphViz", &["DotDiGraph"]),
    ("VectorClocks", &["CausalOrder"]),
    ("ShiViz", &["Host", "Clock"]),
    ("SequencesExt", &["SetToSeq", "SetToSeqs"]),
];

/// Whether TLC computes operator `op` of module `module` in a way the interpreter does not
/// reproduce
pub fn refused(module: &str, op: &str) -> bool {
    REFUSED
        .iter()
        .any(|(m, ops)| *m == module && ops.contains(&op))
}
