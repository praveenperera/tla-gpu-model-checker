//! Java system properties: warpspec evaluates `\cdot` as TLC does only when run with
//! `-Dtlc2.tool.impl.Tool.cdot=true`, as `tlaplus/Examples` runs it, so `TLCGet` of that
//! key once answered the bare key, TLC's answer without the property, and failed the ASSUME
//! `MCCRDT` and `MCReplicatedLog` guard their `\cdot` with. It now reads the property of
//! the TLC run warpspec matches, and any other `-D` key still reads as the key

use crate::harness::{counts, json, run};
use crate::support::{BACKENDS, arg, write_spec};

/// TLC run with `-Dtlc2.tool.impl.Tool.cdot=true` passes both ASSUMEs: 5 generated, 3
/// distinct, depth 3
const SPEC: &str = "---- MODULE Cdot ----
EXTENDS Naturals, TLC
VARIABLE x
ASSUME TLCGet(\"-Dtlc2.tool.impl.Tool.cdot\") = \"true\"
ASSUME TLCGet(\"-Dno.such.property\") = \"-Dno.such.property\"
Init == x = 0
A == x < 3 /\\ x' = x + 1
B == x' = x + 1
Next == A \\cdot B
====
";

#[test]
fn tlcget_reads_the_cdot_property_of_the_tlc_run_warpspec_matches() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let (tla, cfg) = write_spec(
        dir.path(),
        "Cdot",
        SPEC,
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
    );
    for backend in BACKENDS {
        let out = run(&[
            "check",
            arg(&tla),
            arg(&cfg),
            "--cpu",
            "--cpu-backend",
            backend,
            "--json",
        ]);
        let v = json(&out);
        assert_eq!(out.status.code(), Some(0), "{backend}: {v}");
        assert_eq!(counts(&v), (3, 5, 3), "{backend}: {v}");
    }
}
