//! A simulation's `TLCGet("stats")` in a postcondition was a partial record that passed for
//! TLC's: it lacked `behavior`, `actions` and `levelvariance`, and its `levelmean` was the
//! states of a behavior rather than TLC's integer running mean of their levels. A field
//! warpspec knows now reads as TLC's, and the whole record, its `DOMAIN` or a field warpspec
//! does not know stops the check rather than answer what TLC does not

use crate::support::{BACKENDS, tlc, write_module};

/// The exit code and output of simulating `name` twice to depth 3 with seed 1, plus `more`
fn simulate(
    dir: &std::path::Path,
    backend: &str,
    name: &str,
    more: &[&str],
) -> (Option<i32>, String) {
    let mut args = vec!["-simulate", "num=2", "-depth", "3", "-seed", "1"];
    args.extend_from_slice(more);
    args.push(name);
    tlc(dir, backend, &args)
}

/// TLC (2026.12.04): two behaviors of 3 states each fold to `levelmean` 3 and
/// `levelvariance` 0, so `levelmean = 4` is false (exit 10) and the true statement holds
/// (exit 0), with 7 states generated
#[test]
fn a_simulation_s_levels_read_as_tlc_folds_them() {
    let dir = tempfile::tempdir().expect("temp dir");
    let d = dir.path();
    let spec = "EXTENDS TLC\nVARIABLE x\nInit == x = 0\nNext == UNCHANGED x\n";
    write_module(
        d,
        "SimLevelMean",
        &format!("{spec}Post == TLCGet(\"stats\").levelmean = 4"),
    );
    std::fs::write(
        d.join("SimLevelMean.cfg"),
        "INIT Init\nNEXT Next\nPOSTCONDITION Post\n",
    )
    .unwrap();
    write_module(
        d,
        "SimLevelOk",
        &format!(
            "{spec}Post == /\\ TLCGet(\"stats\").levelmean = 3\n\
             \x20       /\\ TLCGet(\"stats\").levelvariance = 0\n\
             \x20       /\\ TLCGet(\"stats\").traces = 2"
        ),
    );
    std::fs::write(
        d.join("SimLevelOk.cfg"),
        "INIT Init\nNEXT Next\nPOSTCONDITION Post\n",
    )
    .unwrap();
    for b in BACKENDS {
        let (code, text) = simulate(d, b, "SimLevelMean", &[]);
        assert_eq!(code, Some(10), "{b}: {text}");
        assert!(
            text.contains("Postcondition Post at line 6, col 9 to line 6, col 37 of module SimLevelMean is false.")
                && text.contains("The number of states generated: 7"),
            "{b}: {text}"
        );

        let (code, text) = simulate(d, b, "SimLevelOk", &[]);
        assert_eq!(code, Some(0), "{b}: {text}");
        assert!(
            text.contains("The number of states generated: 7") && !text.contains("Postcondition"),
            "{b}: {text}"
        );
    }
}

/// TLC (2026.12.04): its record holds `behavior` and `actions`, so `Ops!Post` is false (exit
/// 10), and comparing the whole record holds (exit 0); warpspec knows neither field, so
/// both stop the check (exit 1) rather than answer from a partial record
#[test]
fn a_simulation_s_whole_stats_record_is_refused() {
    let dir = tempfile::tempdir().expect("temp dir");
    let d = dir.path();
    let spec = "EXTENDS TLC\nVARIABLE x\nInit == x = 0\nNext == UNCHANGED x";
    write_module(d, "SimExternalStats", spec);
    std::fs::write(d.join("SimExternalStats.cfg"), "INIT Init\nNEXT Next\n").unwrap();
    write_module(
        d,
        "Ops",
        "EXTENDS TLC\nPost == ~(\"behavior\" \\in DOMAIN TLCGet(\"stats\"))",
    );
    write_module(
        d,
        "SimWholeStats",
        &format!("{spec}\nPost == TLCGet(\"stats\").traces = 2 /\\ TLCGet(\"stats\") # [a |-> 1]"),
    );
    std::fs::write(
        d.join("SimWholeStats.cfg"),
        "INIT Init\nNEXT Next\nPOSTCONDITION Post\n",
    )
    .unwrap();
    for b in BACKENDS {
        for (name, more) in [
            ("SimExternalStats", &["-postCondition", "Ops!Post"][..]),
            ("SimWholeStats", &[]),
        ] {
            let (code, text) = simulate(d, b, name, more);
            assert_eq!(code, Some(1), "{b} {name}: {text}");
            assert!(
                text.contains("TLCGet(\"stats\") in a POSTCONDITION: its field")
                    && text.contains("is not known")
                    && !text.contains("is false"),
                "{b} {name}: {text}"
            );
        }
    }
}
