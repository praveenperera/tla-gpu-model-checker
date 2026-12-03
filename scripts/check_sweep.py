"""Checks every specs/regress model with `warpspec check --json`, compared with TLC's verdicts
and counts in specs/regress/manifest.json, and says why each check that fell back to the CPU
could not use the GPU

Run from the checkout root: `python3 scripts/check_sweep.py WARPSPEC [FLAG...]`, where the
flags go to every check, such as `--compact 2^20`. A failure matches only when warpspec
reports the same kind of failure, on the same property or invariant when TLC names one. Exits
1 when any model disagrees with TLC
"""
import json, subprocess, sys
from collections import Counter


def agrees(tlc, code, v, st, m):
    """Whether warpspec's report `v` (exit `code`, stats `st`) is TLC's result `tlc`"""
    if tlc == "success":
        return code == 0 and (st.get("distinct"), st.get("generated"), st.get("depth")) == (m["distinctStates"], m["totalStates"], m["stateDepth"])
    kind, _, name = tlc.partition(": ")
    if kind == "deadlock failure":
        return v.get("result") == "deadlock"
    if kind == "evaluation error":
        # TLC's evaluation errors exit 75 or 76 or so; 1 is a check that never ran
        err = v.get("error") or {}
        return v.get("result") == "error" and code >= 10 and (not name or err.get("invariant") == name)
    if kind in ("safety failure", "action property failure", "initial property failure", "liveness failure"):
        viol = v.get("violation") or {}
        return v.get("result") == "violation" and (not name or viol.get("property") == name)
    raise SystemExit(f"unknown TLC result {tlc!r}")


bin, extra = sys.argv[1], sys.argv[2:]
rows, bad, kinds = [], [], Counter()
for mod in json.load(open("specs/regress/manifest.json"))["modules"]:
    for m in mod["models"]:
        p = subprocess.run([bin, "check", mod["path"], m["path"], "--json", "--lib", "gen/modules", *extra], capture_output=True, text=True, timeout=600)
        try:
            v = json.loads(p.stdout.strip().splitlines()[-1])
        except Exception:
            v = {"raw": (p.stdout + p.stderr)[-500:]}
        st = v.get("stats") or {}
        backend = v.get("backend")
        off = v.get("gpu_ineligible") or {}
        for b in off.get("blockers", []):
            kinds[(off.get("outcome"), b["kind"])] += 1
        if backend == "cpu" and not off:
            kinds[("cpu", "no gpu_ineligible")] += 1
        ok = agrees(m["result"], p.returncode, v, st, m)
        rows.append((m["path"], backend, p.returncode, ok))
        if not ok:
            bad.append((m["path"], m["result"], p.returncode, backend, json.dumps(v.get("error") or v.get("violation") or v.get("raw"))[:300]))
print("backends:", Counter(r[1] for r in rows))
print("blockers:", dict(kinds))
print("gpu ok:", sum(1 for r in rows if r[1] in ("gpu", "metal") and r[3]), "of", sum(1 for r in rows if r[1] in ("gpu", "metal")))
print("total ok:", sum(1 for r in rows if r[3]), "of", len(rows))
for b in bad:
    print("MISMATCH", b)
sys.exit(1 if bad else 0)
