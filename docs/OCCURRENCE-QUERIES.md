# Using argument summaries for occurrence queries

A cold 5 ms CPU stack sample on M52 at `7782d34` contained `Term::free`
in 74 of 1,309 stacks, mostly in substitution. `Term::metas` appeared
in another 38 stacks, mostly in zonking. Even after the [substitution
probe](SPINE-SUPPORT.md) has visited every local in a shared argument
vector, capture tests and meta checks walk its children again.

## Design before implementation

Test whether we can avoid some repeat walks without growing terms. The
[existing word](../crates/core/src/term/spine.rs) on application arguments
records *syntactic* local occurrences, even shadowed ones. An absent bucket
rules out a free occurrence. If present or unknown, do the usual scope-aware
search. Never infer a free occurrence just from a matching bit. Check
the head separately, including a local head that binds nothing. Preserve
the distinction between binder domain and range and the behavior at ID 0.

Also experiment with recording whether `Meta` occurred in the same walk.
Do not count `Certificate`. Do not look up solutions. A complete summary
can answer this syntactic question, never whether an application is typed,
closed, or already normalized. Use a separate bit and reduce the number
of local buckets by one if needed. Incomplete, malformed or absent results
must take an exact path. Measure consuming only warmed summaries versus
also trying the existing bounded scan on a cold query. No new authority,
serialization, cross-header state or public setters. No change to replay,
fresh IDs, substitution, reduction budgets or eligibility to skip an argument.

Require an independently tested slow reference, proof and review of the
shortcut, a regression showing repeated visits, and release measurements
before retaining the change.

## Decision

Read only summaries that the existing bounded substitution scan has already
computed. On the 96-argument regression `free_skips_arguments_known_not_to_contain_the_id`,
checking a missing ID visited 98 terms before the change. With warm arguments
it now visits two: the application and its head. For an unknown vector the
query searches its children as before; it never starts a speculative scan.

The scanner still returns a union of local buckets, but now also sets the
high bit for `Meta`. Store the **complement** in the same atomic word. For
example, all ones means a complete scan found neither locals nor holes. A
zero word (never scanned, invalidated, or completely saturated) tells us
nothing. A nonzero word answers the meta question exactly. For locals only
a set absence bit can end the search; a cleared bit can also mean a tag
collision or a bound occurrence. Even a saturated result can be returned by
the scanner to its immediate caller, but a later reader must fall back.
See the [formal review](OCCURRENCE-QUERIES-REVIEW.md) and [Lean model](../formal/Naktam/OccurrenceQueries.lean).

Two alternatives were less attractive:

* A separate ready bit reduced the number of local buckets from 63 to 62
  on this host. The changed collision pattern helped M52 but raised M42
  allocation calls from 33.14 to 33.49 million and M31 from 11.14 to 11.33
  million. The complement keeps the old modulus without adding storage.
* Filling cold vectors during `free` saved few allocations and could walk
  a whole vector before an early hit. In an exploratory M52 run with
  allocation instrumentation, eager filling took 10.75 s against 8.20 s
  for warmed-only reads. These single runs are not stable speed estimates.

## Correctness checks

`occurrence_queries_match_full_walks_before_and_after_sharing` compares
both queries to full recursive references before and after substitution
probes, including under binders, with replacement heads, colliding IDs,
certificates, late uses beyond the scan limit and malformed applications.
The spine tests cover saturation, concurrent scans, detached and unique
edits. The frozen surface changed only for private constants and the name
of the atomic field. No public API, serialization or kernel rule changed.

A separate release build checked every shortcut during reduced replay
checks of the three clients. For each excluded ID, `Term::any` searched
for *any* matching local in the arguments, even a shadowed one. For each
known meta answer it searched for a `Meta` node. All answers agreed:

| Client | Excluded local | Meta present | Meta absent |
|---|---:|---:|---:|
| M31 | 204,470 | 8,118 | 133,686 |
| M42 | 810,382 | 4,226 | 375,198 |
| M52 | 3,191,745 | 7,850 | 1,218,337 |

These are query counts, not distinct vectors. Neither the extra walks nor
the counters are in the timing builds. In a follow-up M52 CPU sample,
`free` appeared in 74/2,688 stacks (2.8%, previously 5.7%) and `metas` in
20/2,688 (0.7%, previously 2.9%). This is directional: the load differed,
and `metas` no longer uses the `any` callback, so inlining can differ too.

The release `production_series` differential covered M31, M42 and M52 in
one 15-entry sequence: original, binder insertion, literal edit, restore,
then another client. Incremental checking and execution agreed with clean
checking (copying substitution, no reduction reuse) on the pre-erasure
state. The executable matched fresh call-local replay. Those controls
share the new queries, hence the separate recursive comparisons above.

`tests/check.py --cache --batch --jobs 6` passed on the isolated [M64
snapshot](benchmarks/mathlib-eq-inputs.json): 1,066 modules in both default
and reduced replay (695 accepted, 363 expected rejections, eight known
limitations), 123 evaluations and 13 original corpus hashes. A separate
[selection of M65 inputs](benchmarks/mathlib-free-inputs.json) passed both
modes on `PolynomialDivision` and the four M65 clients, including the
`WrongSign` rejection and six true results from `RationalClient`. This is
not a full run on the changing Mathlib checkout.

`nix develop --offline .#formal -c env RUST_TEST_THREADS=4 make verify`
passed, including construction and interchange workflows, kernel isolation,
the 2,047-declaration Lean audit and 8,203 Rust/Lean comparisons.
`tests/check-graphs.py` agreed with fresh checks on 72 entries per mode,
including 18 failures. The previous release also gave identical diagnostics
and reuse counts for those entries in default and verbose reduced batches.
`tests/check-speed.py` matched outputs on `tests/transport.nk` and
`naktam-pkgs/main.nk` over three alternating reduced trials.

## Release measurements

`slots` is `7782d34`, `free` adds the occurrence queries. Both use the
same pinned M62 clients (`9466c9f`). The paired CLI and editor runs follow
the [previous protocol](DEMAND-INDEX.md#release-results), swapping CPU sets
between trials. The machine was shared with other work, including separate
Mathlib checks. The serial checks and last two editor pairs ran after
compiler verification. Compare only within each experiment. Temporary
paths in the raw data use `$SLOTS`, `$FREE` and `$MATHLIB`.

### Serial cold checks

[Three alternating trials](benchmarks/mathlib-free-serial.json) per binary,
`tests/check-speed.py --reduced --runs 3`, CPUs 8–11, no profiling or disk
proposals. All output matched.

| Client | Median wall seconds | Median CPU seconds | Wall decrease |
|---|---:|---:|---:|
| M31 | 1.413 → 1.350 | 1.404 → 1.341 | 4.5% |
| M42 | 2.702 → 2.585 | 2.684 → 2.569 | 4.3% |
| M52 | 8.096 → 7.600 | 8.020 → 7.553 | 6.1% |

### Paired command-line checks

[Timings in seconds](benchmarks/mathlib-free-time.json) before → after,
using `tests/resources.py` with `--timings --reduced`. Cold is the median
of three process wall times. Unchanged and local edits are mean entry times
from two four-entry sessions. Pair and partial totals are single processes.

| Client | Cold | Unchanged | Add binder | Edit literal | Distinct-client pair |
|---|---:|---:|---:|---:|---:|
| M31 | 1.573 → 1.377 | 0.082 → 0.082 | 0.105 → 0.096 | 0.102 → 0.094 | 3.476 → 3.412 |
| M42 | 3.184 → 3.984 | 0.189 → 0.211 | 0.218 → 0.233 | 0.227 → 0.204 | 6.706 → 5.683 |
| M52 | 9.394 → 8.453 | 0.261 → 0.265 | 0.366 → 0.356 | 0.338 → 0.334 | 12.946 → 11.532 |

| Client | Pair: second | Insert value | Replace with function | Partial total |
|---|---:|---:|---:|---:|
| M31 | 2.036 → 1.795 | 0.154 → 0.110 | 0.663 → 0.475 | 2.448 → 2.011 |
| M42 | 2.184 → 1.970 | 0.339 → 0.343 | 2.217 → 2.165 | 7.025 → 6.865 |
| M52 | 3.073 → 2.416 | 0.625 → 0.472 | 4.645 → 4.179 | 16.667 → 13.298 |

The paired cold M42 result was 25% slower. The M52 candidate alone ranged
from 8.37 to 12.14 s. Pair and partial totals improved for all three, but
one run under variable contention does not establish a batch speedup. The
warm results are mixed.

### Reuse and memory

The input hashes, proposal reuse and independently replayed header counts
matched in both builds, with and without allocation instrumentation. Each
cell gives proposals / kernel headers. The last two columns add an
independent import and then shift the submitted IDs by binding a parameter.

| Client | Unchanged | Either local edit | Second client | Insert value | Replace with function |
|---|---:|---:|---:|---:|---:|
| M31 | 662 / 647 | 661 / 647 | 650 / 357 | 650 / 647 | 650 / 0 |
| M42 | 1,776 / 1,755 | 1,775 / 1,755 | 1,766 / 65 | 1,766 / 1,755 | 1,766 / 0 |
| M52 | 2,648 / 2,629 | 2,647 / 2,629 | 2,476 / 2,285 | 2,640 / 2,629 | 2,640 / 0 |

[Separate glibc counter runs](benchmarks/mathlib-free-allocations.json)
recorded identical allocation counts for all 12 workloads. The new binary
requested one additional byte per process; the executable path was one
byte longer. Peak RSS differed by at most 224 KiB. The table gives the new
build's peak MiB, not cumulative allocation volume.

| Client | Cold | Edit session | Distinct clients | Partial overlap |
|---|---:|---:|---:|---:|
| M31 | 46 | 48 | 92 | 96 |
| M42 | 85 | 102 | 171 | 232 |
| M52 | 206 | 216 | 366 | 530 |

### Rejection and recovery

[Two M62 batches](benchmarks/mathlib-free-m62.json) took 46.48 → 47.35 s
and 49.20 → 43.67 s. `WrongPoint` and `WrongWitness` produced identical
errors. Recovery of `LocalQuotientAPI` reused 2,936 proposals and 2,914
kernel headers. `OuterAPI` and `RatioAPI` each reused 2,926 proposals,
with 1,850 and 1,826 kernel headers respectively.

### Editor

[Median elapsed seconds](benchmarks/mathlib-free-editor.json) over four
pairs of language servers. Each edit waited for both responses. All
versions and diagnostics matched, including invalid edits and repairs.

| Client | Open | Same text | Add binder | Edit literal | Invalid | Repair |
|---|---:|---:|---:|---:|---:|---:|
| M31 | 2.149 → 2.285 | 0.033 → 0.021 | 0.245 → 0.214 | 0.230 → 0.196 | 0.088 → 0.124 | 0.225 → 0.150 |
| M42 | 6.779 → 6.818 | 0.078 → 0.087 | 0.390 → 0.402 | 0.509 → 0.334 | 0.362 → 0.291 | 0.357 → 0.372 |
| M52 | 16.532 → 16.979 | 0.139 → 0.125 | 1.068 → 0.969 | 1.174 → 0.823 | 0.691 → 0.878 | 0.959 → 0.780 |

Opening was slightly slower in all three editor medians. Literal edits
were faster in all three, but other edits went in both directions. The
clearest benefit is fewer repeated tree walks and lower serial cold times,
not a consistent editor gain. No work is saved on cold vectors or possible
local matches, and the change does not reduce linking, allocation or the
cost of retaining a session.
