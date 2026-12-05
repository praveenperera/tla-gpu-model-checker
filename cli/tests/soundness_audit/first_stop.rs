//! The search that writes `_POSSIBLE`'s witness log met every failure of a level and then
//! reported the one it ranked first, a deadlock or the invariant earliest in the cfg, while
//! its witnesses and totals stopped at the first failure one-worker TLC meets; the verdict,
//! its trace and the witnesses now all come from that first failure

use serde_json::{Value, json};

use crate::harness::{json, run};
use crate::support::{BACKENDS, arg, write_spec};

/// TLC (2026.11.28): x = 0 expands first, so Inv fails at x = 2 before the deadlock at x = 1,
/// exit 12, `[Seen |-> 1, Never |-> 0]`
const INV_BEFORE_DEADLOCK: &str = "---- MODULE InvBeforeDeadlock ----
EXTENDS Naturals, _Possible
VARIABLE x
Init == x \\in {0, 1}
Next == x = 0 /\\ x' = 2
Inv == x # 2
Seen == x = 2
Never == x = 3
====
";

/// TLC (2026.11.28): x = 1 comes first among x = 0's successors, so B fails before A, exit
/// 12, `[Seen |-> 1, Late |-> 0]`
const INV_ORDER: &str = "---- MODULE InvOrder ----
EXTENDS Naturals, _Possible
VARIABLE x
Init == x = 0
Next == (x' = 1) \\/ (x' = 2)
A == x # 2
B == x # 1
Seen == x = 1
Late == x = 2
====
";

/// The exit code and report of checking `tla` with `cfg` on `backend`, one thread
fn check(
    dir: &std::path::Path,
    name: &str,
    tla: &str,
    cfg: &str,
    backend: &str,
) -> (Option<i32>, Value) {
    let (spec, conf) = write_spec(dir, name, tla, cfg);
    let out = run(&[
        "check",
        arg(&spec),
        arg(&conf),
        "--cpu",
        "--cpu-backend",
        backend,
        "--threads",
        "1",
        "--json",
    ]);
    (out.status.code(), json(&out))
}

/// The trace's states, as the values of `x`
fn xs(v: &Value) -> Vec<Value> {
    v["trace"]
        .as_array()
        .map(|t| t.iter().map(|s| s["vars"]["x"].clone()).collect())
        .unwrap_or_default()
}

#[test]
fn a_witness_search_reports_the_failure_tlc_meets_first() {
    let dir = tempfile::tempdir().expect("temp dir");
    for b in BACKENDS {
        let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n_POSSIBLE Seen Never\n";
        let (code, v) = check(dir.path(), "InvBeforeDeadlock", INV_BEFORE_DEADLOCK, cfg, b);
        assert_eq!(code, Some(12), "{b}: {v}");
        assert_eq!(v["result"], "violation", "{b}: {v}");
        assert_eq!(v["violation"]["property"], "Inv", "{b}: {v}");
        assert_eq!(xs(&v), [json!(0), json!(2)], "{b}: {v}");
        assert_eq!(
            v["postcondition"]["printed"],
            json!(["[Seen |-> 1, Never |-> 0]"]),
            "{b}: {v}"
        );

        let cfg = "INIT Init\nNEXT Next\nINVARIANTS A B\n_POSSIBLE Seen Late\n";
        let (code, v) = check(dir.path(), "InvOrder", INV_ORDER, cfg, b);
        assert_eq!(code, Some(12), "{b}: {v}");
        assert_eq!(v["violation"]["property"], "B", "{b}: {v}");
        assert_eq!(xs(&v), [json!(0), json!(1)], "{b}: {v}");
        assert_eq!(
            v["postcondition"]["printed"],
            json!(["[Seen |-> 1, Late |-> 0]"]),
            "{b}: {v}"
        );
    }
}
