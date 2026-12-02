# FuzzTLA campaign cpu-2026-12-02

This is the first differential campaign of warpspec against TLC on modules FuzzTLA generated. It ran on the CPU. See [docs/fuzzing.md](../../../docs/fuzzing.md) for how the campaign runs and how entries are classified.

## Setup

- **FuzzTLA:** `5d81e3edd4fe0085f2c4db34809f1b73ae91d77c`, `--how=pbt`.
- **Run:** seed 20261202, 4,000 entries, generation size 500. Labels are excluded from generation (see F2).
- **Checkers:** TLC, Apalache and warpspec (the generic checker). warpspec ran through `cargo xtask fuzz adapter`: `warpspec check --cpu --threads 1`, a 240 s limit, 3 workers, `--max-cpus 10`.
- **Duration:** 2 h 0 min wall-clock.
- **warpspec build:** a release build of this branch (master `48feb8d` plus `xtask/` only).

## Results

| | Entries |
|---|---:|
| Entries in the corpus (generated plus FuzzTLA's known-defect copies) | 4,477 |
| Checked by warpspec | 4,000 |
| `agree` | 1,811 |
| `refused/unsupported` | 1,903 |
| `disagree` | 274 |
| of which TLC's own behaviour (`tlc_rejects_constant_false` 226, `tlc_integer_limit` 3) | 229 |
| of which candidate warpspec bugs (`verdict`) | 45 |
| `timeout` (240 s) | 3 |
| `tlc_inconclusive` (TLC crashed) | 9 |
| `fault` | 0 |
| `unchecked` (rejected by FuzzTLA's parser or matched a known-defect signature) | 477 |

Refusals never count as agreement. Of the 1,903 refusals, TLC itself failed on 1,599 (FuzzTLA's generator often produces modules that error), passed on 88, found a counterexample on 166 and crashed on 50. Of the 2,085 entries both checkers decided, 1,811 agree (87%). Once TLC's own behaviour is set aside, 45 entries (2.2%) disagree.

`summary.json` holds the counts, the verdict pairs and the commonest refusal messages. `entries.tsv` has one row per entry. `bugs/<hash12>/` holds each candidate's extracted module and cfg, and `families.tsv` maps each candidate to its family below.

## Findings

All 45 candidate bugs reproduce outside FuzzTLA: TLC 2026.11.28 (rev 40a7882, `tools/tla2tools.jar -deadlock`) against the adapter. Each falls into one of the families below. Each family has a minimal module and cfg in `regress-candidates/` whose TLC result is the expected one. warpspec currently disagrees on all of them, so they are regress candidates that are expected to fail until `gen/` is fixed. They are not in `specs/regress/`.

| Family | Entries | Severity | What happens | Regress candidate | TLC | warpspec |
|---|---:|---|---|---|---|---|
| F5: CHOOSE with no witness | 6 | Soundness: a missed error | `CHOOSE x \in S : P` where no element satisfies `P` evaluates to some value instead of failing. In an invariant this gives a pass. In an `\E` domain the action fires. In other entries the invented value produces a spurious violation | `FuzzChooseNone`, `FuzzChooseNoneNext` | 76, 75 | pass (3 distinct) |
| F7: error in an empty `\E` domain | 2 | Soundness: a missed error | An evaluation error while computing an action's `\E` domain is lost when the domain comes out empty (`{e} \ {e}`, `{q \in S : FALSE}`, `CASE` with no true arm giving a set). A non-empty domain, or the same expression in an invariant, errors correctly | `FuzzEmptyDomainError` | 75 | pass (1 distinct) |
| F8: error inside `ENABLED` | 1 | Soundness: a wrong verdict | An evaluation error inside `ENABLED e` in an invariant becomes a violation, and `~ENABLED e` also gives a violation. The same expression without `ENABLED` gives 76 | `FuzzEnabledError` | 75 | violation (12) |
| F1: invariant-tightened range | 17 | Wrong verdict, fail-closed | Integer ranges are tightened from invariant bounds (docs/architecture.md), so the state that violates `Inv == x < 2` falls outside the encoding and the check stops with `encoding_overflow` instead of reporting the violation | `FuzzInvRange` | 12 | error 75 |
| F3: value shape grows after Init | 17 | Spurious stop, fail-closed | With no TypeOK, a variable's tuple length or function domain comes from Init alone (`gen/src/ty.rs`, the `CV::Fun(_) \| CV::Tup(_)` arm, read by the triage subagent and not checked by me). A longer tuple or wider domain built by Next is then an `encoding_overflow`. Ten entries are tuples and seven are functions or records holding them | `FuzzTupleGrow`, `FuzzFnDomainGrow` | pass (2 distinct) | error 75 |
| F4: evaluation order | 2 | Low: both answers are real | One reachable state errors and another violates `Inv`. TLC reports the error it reaches first, and warpspec reports the violation | `FuzzEvalOrder` | 75 | violation (12) |
| F2: parameterized labels | (excluded) | Refusal | `lbl(q) :: e` fails to parse (``expected `)` ``). This was 10 of 17 refusals in a 100-entry probe, so the campaign set the generator to ignore labels | `FuzzParamLabel` | pass (1 distinct) | stopped, generation |

Candidates by family are in `families.tsv`. F1 and F3 never turn a violation or an error into a pass: warpspec still exits non-zero. F5, F7 and F8 are the families that can report a pass, or a violation, that TLC does not.

## TLC-side disagreements

None of these is a warpspec bug, so `fuzz report` keeps them out of the candidate list:

- **`tlc_rejects_constant_false` (226):** TLC exits 150 on an invariant or property that is constantly FALSE ("The property of Prop is equal to FALSE", or "The spec is trivially false because FALSE is false." for one that reduces to FALSE). warpspec reports the violation every behaviour has (216 entries). In the other 10 it reports the invariant evaluation error its search reaches first, and TLC reports that same error once the property is removed.
- **`tlc_integer_limit` (3):** TLC's 32-bit integers overflow where warpspec's wider integers carry on.

## Other observations

- **Refusals:** compile-time evaluation errors become refusals rather than verdicts. The commonest refusal messages are evaluation failures found while typing Init: "CHOOSE with no element that can satisfy it" (358 + 153 + 69), "evaluation error" (348 + 90 + 55) and `Head of <<>>`. TLC reports most of these as errors (exit 75 to 77), so warpspec could give them a verdict instead of refusing. 207 refusals are untyped variables whose Init does not enumerate.
- **Suspect range inference:** 53 refusals read `initial value N does not fit Int { lo: …, hi: … }`. That is range tightening (as in F1) excluding a value Init itself produces. Not reduced.
- **Timeouts:** three entries ran past 240 s: 140452ad6f3f (TLC pass), 57c320c75a46 (TLC fail) and c6bfc4e89d42 (TLC counterexample). Not investigated.
- **Error-path exit codes:** TLC's command line exits 255 on a division by zero, while FuzzTLA records TLC's in-process code 75 (the adapter follows FuzzTLA). An invariant that errors in an initial state gives TLC 75 but warpspec 76. Both are the same failure kind, so the comparison is unaffected.
