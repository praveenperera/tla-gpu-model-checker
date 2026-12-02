# Differential fuzzing with FuzzTLA

[FuzzTLA](https://github.com/tlaplus/model-checker-hardening) generates random TLA+ modules and checks each one with several model checkers, then flags the modules on which they disagree. warpspec plugs into it as FuzzTLA's *generic checker*, a third checker beside TLC and Apalache. Every generated module is checked by all three, and `cargo xtask fuzz report` compares warpspec's answer with TLC's.

FuzzTLA, Maven, and the JDK it builds with are dev-time oracles. `cargo xtask fuzz setup` downloads them into `~/.cache/tla-gpu/fuzztla`, and nothing warpspec ships uses them.

## Running a campaign

```sh
# once: Temurin JDK 25, Maven 3.9.11 (both checked against their published digests) and
# FuzzTLA at the pinned commit, built with `mvn -DskipTests package`
cargo xtask fuzz setup

# the warpspec binaries the adapter runs
CARGO_TARGET_DIR=~/.cache/tla-gpu/target-fuzz cargo build --release -p warpspec -p tla-gpu-gen

# a pbt corpus that runs TLC, Apalache and warpspec on every entry
cargo xtask fuzz init --corpus ~/.cache/tla-gpu/fuzz-corpora/c1 --max-entries 6000 --seed 1

# hours of CPU time: submit it with `homebased task run` rather than running it in a shell
cargo xtask fuzz run --corpus ~/.cache/tla-gpu/fuzz-corpora/c1 --max-cpus 6

# classify every entry and write results/fuzz/c1/
cargo xtask fuzz report --corpus ~/.cache/tla-gpu/fuzz-corpora/c1

# the module and cfg warpspec checked for one entry, to reproduce or reduce it
cargo xtask fuzz extract --corpus ~/.cache/tla-gpu/fuzz-corpora/c1 6a93c60e /tmp/repro
```

`fuzz init` passes FuzzTLA a `[generic]` table whose executable is the xtask binary itself, running `cargo xtask fuzz adapter`. FuzzTLA copies that binary into the corpus's `tools/`, so the corpus keeps running even if the checkout changes. Beyond FuzzTLA's defaults, `init` sets:

- `checkers = ["tlc", "apalache", "generic"]`.
- `apalache = false` in the generic table, because warpspec reads neither the `Apalache` nor the `Variants` module. FuzzTLA then generates no folds or variants for any checker.
- `label` in `[generator] ignore`, unless `--labels` is passed. warpspec's parser rejects labels with parameters (`l(p) :: e`), which FuzzTLA generates inside quantifiers and actions. They were 10 of the 17 refusals in a 20-entry trial run, so leaving them in would mostly measure that one gap.
- A warpspec limit per check (`--warpspec-timeout`, default 240 s) below FuzzTLA's own limit for the generic stage, and a memory scope of 8 GB per invocation, because each check builds a runner with rustc.

## The adapter

FuzzTLA writes each module and its TLC cfg (`SPECIFICATION Spec`, `INVARIANT Inv`, and `PROPERTY Prop` when the module has a property) into a fresh directory and runs:

```sh
xtask fuzz adapter --warpspec <bin> --cache-dir <dir> --timeout 240 FuzzInput.cfg FuzzInput.tla
```

The adapter replaces any `CHECK_DEADLOCK` line with `CHECK_DEADLOCK FALSE`, because FuzzTLA runs TLC with `-deadlock`. It then runs `warpspec check --cpu --threads 1 --json --no-trace --no-cache --slots 2^24` and turns the JSON report into what FuzzTLA reads from a TLC-compatible tool:

| warpspec result | Adapter exit status | FuzzTLA verdict |
|---|---:|---|
| `ok` | 0, plus TLC's `N states generated, M distinct states found, 0 states left on queue.` line | `pass`, with M compared against TLC's distinct states |
| false assumption | 10 | `counterexample` |
| deadlock | 11 | `counterexample` |
| invariant or action property violated | 12 | `counterexample` |
| temporal property violated | 13 | `counterexample` |
| evaluation error, including `encoding_overflow` | 75 or 76 | `fail` (spec_eval) |
| refused: generation error, full table | 1 | `crash`: never compared |
| generator crash: a generation stop whose message is a Rust panic, or empty as after a signal | 3 | `crash`: never compared, reported as a `fault` |
| warpspec fault: build failure, runner crash, unreadable output, or an exit status other than the one its report names (such as a signal after a complete report) | 3 | `crash`: never compared |
| ran past the adapter's limit | 4 | `crash`: never compared |

warpspec reports an evaluation error in an action and a successor value outside its state encoding under the same `encoding_overflow` kind, and FuzzTLA records no failure detail for a generic checker. The adapter therefore passes both on as an evaluation error, as warpspec's own exit status does. When TLC errors too, the entry counts as `agree`. When TLC passes or finds a violation, it lands in `disagree`, where reproducing it tells an encoding limit (a fail-closed stop) from a wrong error.

FuzzTLA treats an exit status outside TLC's table as a crash and leaves that entry out of every comparison, so a refusal can never count as agreement. The adapter's first output line is a tag such as `warpspec-fuzz: refused unsupported: <message>`. FuzzTLA saves that line in the entry's `.stacktrace` file, and `fuzz report` reads it back to separate refusals from faults and timeouts.

## Classes

`fuzz report` merges every copy of an entry across the corpus's directories and compares warpspec's record with TLC's:

| Class | Meaning |
|---|---|
| `agree` | Same verdict as TLC; when both fail, the same kind of failure (a rejected spec, codes 150 and 151, or a failed evaluation, codes 75 to 77); when both pass, the same number of distinct states |
| `refused/unsupported`, `refused/capacity` | warpspec declined the module. A documented limit, not agreement |
| `disagree` | Different verdict, failures of different kinds, or both pass with different distinct-state counts. A bug in warpspec, or a TLC quirk to triage |
| `fault` | warpspec itself failed: a build error, a runner crash, or output the adapter could not read. A bug in warpspec |
| `timeout` | The check ran past the adapter's limit |
| `tlc_inconclusive` | warpspec answered but TLC crashed or timed out, so there is nothing to compare against |
| `unchecked` | warpspec never saw the entry: the parser rejected it, it matched a FuzzTLA known-defect signature, or the run stopped first |

Each `disagree` entry also gets a triage label. Only a label under which warpspec's answer is right without a verdict from TLC keeps the entry out of the candidate bugs; where TLC gives no usable verdict, the entry stays a candidate to recheck:

| Triage | Meaning |
|---|---|
| `tlc_rejects_false_invariant` | TLC fails with code 150 ("The invariant of Inv is equal to FALSE") before the search, and warpspec reports a counterexample. Every reachable state violates the invariant, so warpspec is right whichever violation it names. Not a candidate |
| `tlc_rejects_false_property` | TLC fails with code 150 on a property ("The property of Prop is equal to FALSE", or "The spec is trivially false because FALSE is false." for one TLC reduces to FALSE), and warpspec reports a counterexample or an evaluation error. TLC gives no verdict on the invariant, and FuzzTLA records no detail of warpspec's answer, so a wrong `Inv` result would hide here. A candidate: recheck it with the `PROPERTY` line removed |
| `tlc_integer_limit` | TLC fails with "TLC can't handle a number this big" (its integers are 32-bit) where warpspec's wider integers carry on. TLC has no verdict to compare, so it is a candidate to check by hand |
| `verdict` | Any other verdict mismatch: a candidate bug |
| `state_count` | Both pass with different distinct-state counts: a candidate bug |
| `failure_kind` | Both fail, but one rejected the spec before the search where the other's evaluation failed: a candidate bug |

The report writes `summary.json` (counts, refusals by TLC's verdict, the commonest refusal messages, and the candidate bugs), `entries.tsv` (one row per entry with its class, triage, each checker's verdict, exit code and distinct count), and, for each candidate bug (any disagreement but `tlc_rejects_false_invariant`, or a `fault`), the extracted module and cfg under `bugs/<hash prefix>/`, a directory each run rebuilds. Apalache's verdict appears as a column for context only, because TLC and Apalache already differ on many generated modules (FuzzTLA's [conformance reports](https://github.com/tlaplus/model-checker-hardening/tree/main/conformance) list the known differences).

## Results

The results of each campaign are in `results/fuzz/<corpus>/`.

| Campaign | Checked | Agree | Refused | Disagree | Candidates | Confirmed bugs | Fault | Timeout |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| [cpu-2026-12-02](../results/fuzz/cpu-2026-12-02/README.md) | 4,000 | 1,811 | 1,903 | 274 | 88 | 48 | 0 | 3 |

Of the first campaign's 88 candidates, 37 agree once TLC's rejected FALSE property is removed and 3 have no TLC verdict (an integer overflow). The 48 confirmed bugs fall into six families, each with a minimal regress candidate in `results/fuzz/cpu-2026-12-02/regress-candidates/`. Three of the families are soundness bugs, where warpspec reports a pass or a violation that TLC does not: a `CHOOSE` with no witness, an evaluation error inside an empty `\E` domain, and an evaluation error inside `ENABLED`.
