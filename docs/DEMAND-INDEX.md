# Selecting reduction candidates

On [the occurrence-summary baseline](SPINE-SUPPORT.md) (`0751b3a`), 241
of 3,105 M52 CPU stack samples contained a structural comparison. 201 of
those comparisons came directly from `reduce` (150 elaborator, 51 kernel).
The question here is whether to change **which** comparisons are tried,
not weaken the comparison itself.

In a temporary release build a counter around the existing comparison in
`reduce` counted 4,205,565 candidate comparisons during a cold reduced M52
check, only 433,731 exact matches. 1,964,180 misses had identical head and
arity; 1,798,953 of these differed in the last argument but only 98,202 in
its immediate head. For example, two terms differing under the same outer
projection can evict each other because the existing selector sees only
the projection. More than two such demands in a cycle defeat two-way reuse.

## Design before implementation

Try distinguishing these cases with a bounded sample of the trailing
argument path. Keep the existing 64 two-way buckets and lazy allocation.
An index may ignore syntax, include shallow tags from nested applications
or collide completely. It can affect only which candidates survive or are
tried. No fingerprint is evidence of a match. Never use a lookup from the
environment, allocate an ID, traverse an entire input or touch literal
caches to compute a slot. Keep the complete structural `Term` comparison,
all trace guards and charging, independent kernel replay and fresh fallback.

Prove the choice of candidate is irrelevant to replay given exact equality
and trace prerequisites, review separately, reproduce the collision before
changing the code, and compare cold, warm, edited and overlapping clients.
Keep only a measured improvement.

## Alternative layout

The one-path prototype already removed 5.46 M cold M52 allocations. Sampling
two longer paths saved only another 0.24 M. Test 128 one-entry slots against
64 two-entry buckets, with the same memory bound and four-link path. A
single entry avoids a second equality check and the shift on insertion,
but may displace a needed neighbor.

## Decision

Keep 64 buckets with two entries each. [The implementation](../crates/kernel/src/normalize.rs)
changes only `slot` in production. It mixes the existing shallow tag of the
last argument with the tags reached by following up to four more trailing
arguments. Stop at the first empty or non-application spine. This does not
walk the whole term, store metadata, allocate memory or consult the typing
environment. The matching predicate, including complete syntax equality,
is unchanged. See the [review](DEMAND-INDEX-REVIEW.md) and
[Lean lemmas](../formal/Naktam/DemandIndex.lean).

Exploratory cold M52 checks with allocation instrumentation (millions of
calls): baseline 104.04, four-link path 98.59, two eight-link paths 98.35,
direct mapping 111.65, four-way 96.96. The four-way prototype saved some
more allocations but did not improve the paired M52 time against two-way
(7.55 s for both, one trial). Keep the simpler choice without doubling the
number of possible structural comparisons or changing the frozen layout.

`cycling_projection_arguments_keep_distinct_demands_available` failed its
storage-sharing assertion before the fix: three `alias (project x)` terms
with different local IDs evicted each other. They now stay available. The
complementary `deep_slot_collisions_preserve_residuals_and_charges` hides
ID and name changes below twelve projections. The selector must collide,
but results, remaining steps and peak depth must agree with reuse disabled
at four depths and four budgets. The existing middle-argument collision
and environment-change tests remain in force.

Repeating the comparison census gave 3,884,102 exact comparisons and
457,259 hits, with 838,758 same-head/same-arity misses. Thus the new index
removed 57% of those misses and 7.6% of comparisons overall. This counts
calls at the candidate gate, not all recursive term comparisons. Hits can
still require comparing large structurally equal trees. It is not a general
optimization of `PartialEq`.

## Validation

`tests/check-graphs.py` matched fresh outcomes on 72 entries including 18
failures per mode (default and cache-backed reduced). A baseline comparison
also matched exact diagnostics and reuse counts on those graphs in default
and verbose reduced batches. `tests/check-speed.py` matched release output
for `tests/transport.nk` and `naktam-pkgs/main.nk` over three alternating
trials. The frozen kernel surface and definition-access tests passed
without changing either inventory.

A separate instrumented build recomputed every hit with reuse disabled,
starting at the caller's real remaining fuel and depth. The resumed result,
remaining fuel, depth peak, fresh cursor and empty relevant caches matched
on M31/M42/M52 (at least 60,000 / 190,000 / 450,000 hits respectively;
counters reported every 10,000). The timing binaries do not contain these
checks or the comparison census.

The 15-entry release `production_series` differential passed: M31, M42 and
M52, each with API, binder insertion, literal edit, restore and second
client. Clean full checking used copying substitution and no reduction
reuse. Both incremental validation and execution matched its pre-erasure
state, and a fresh call-local kernel replay produced the same executable.

`nix develop --offline .#formal -c env RUST_TEST_THREADS=4 make verify`
passed, including construction and interchange tests, isolated kernel,
frozen inventories, the 1,972-declaration Lean audit and 8,203 Rust/Lean
comparisons.

`tests/check.py --cache --batch --jobs 6` passed on an isolated M63
snapshot: 1,062 modules checked in default and reduced replay (692 positive,
362 expected rejections, 8 known limitations), 122 evaluations and 13
original corpus hashes. A separate snapshot of the in-progress M64 changes
passed both modes on the two modified polynomial modules and four M64
fixtures, including rejection of `WrongFactor` and eight true numerical
results. This is not a full M64 run. [Input digests](benchmarks/mathlib-eq-inputs.json)
identify both snapshots relative to M62. The live checkout was not modified.

## Release results

`mask` is the previous release (`0751b3a`); `slots` has the four-link
selector. Compare the same pinned M62 clients (`9466c9f`) in both cases.
The measurements follow the [previous protocol](SPINE-SUPPORT.md#measurements).
Use `tests/resources.py` with `--timings --reduced`, no disk proposals,
rotating the binaries across disjoint CPU sets. These jobs shared a machine
with other verification work. The separate serial cold checks and the last
two editor pairs ran after compiler verification finished.

### Serial cold checks

[Three alternating checks](benchmarks/mathlib-eq-serial.json) per binary
using `tests/check-speed.py --reduced --runs 3`, CPUs 8–11, no profiling.
All output matched. Temporary paths replaced with `$MASK`, `$SLOTS` and
`$MATHLIB`. These timings should be compared within this run, not directly
to the earlier benchmarks taken under different load.

| Client | Median wall seconds | Median CPU seconds | Wall decrease |
|---|---:|---:|---:|
| M31 | 0.974 → 0.890 | 0.968 → 0.885 | 8.6% |
| M42 | 2.829 → 2.381 | 2.803 → 2.370 | 15.9% |
| M52 | 8.505 → 8.160 | 8.440 → 8.107 | 4.1% |

### Paired CLI measurements

[Raw timings](benchmarks/mathlib-eq-time.json) in seconds before → after.
Cold checks are median process wall times over three trials, warm checks and
local edits are mean entry times over two sessions. Pair and partial totals
are single processes. Changes of a few milliseconds are inconclusive.

| Client | Cold | Unchanged | Add binder | Edit literal | Distinct-client pair |
|---|---:|---:|---:|---:|---:|
| M31 | 1.572 → 1.352 | 0.095 → 0.074 | 0.113 → 0.099 | 0.095 → 0.087 | 3.835 → 3.749 |
| M42 | 4.400 → 3.957 | 0.220 → 0.193 | 0.242 → 0.219 | 0.226 → 0.213 | 7.352 → 6.156 |
| M52 | 10.491 → 8.937 | 0.287 → 0.278 | 0.387 → 0.382 | 0.353 → 0.368 | 12.648 → 12.931 |

| Client | Pair: second | Insert value | Replace with function | Partial total |
|---|---:|---:|---:|---:|
| M31 | 2.111 → 2.081 | 0.112 → 0.143 | 0.464 → 0.625 | 1.814 → 2.354 |
| M42 | 2.395 → 2.000 | 0.239 → 0.255 | 1.521 → 1.507 | 6.174 → 5.586 |
| M52 | 2.833 → 2.769 | 0.478 → 0.497 | 5.461 → 4.396 | 15.471 → 16.957 |

The [previous proposal and kernel counts](DECLARATION-DEMANDS.md#cli-latency-and-reuse)
matched across binaries and counter runs, as did input hashes. For example,
M52 reinstates 2,629 independently replayed headers unchanged and on either
local edit, 2,285 for the second distinct client and none when the added
import shifts submitted binders. The initial M52 pair and partial totals
were slower even though their last entries improved. Contention was high.
[Two additional pairs](benchmarks/mathlib-eq-repeat52.json) with lighter
load and swapped CPUs instead gave 10.15 → 9.91 s and 9.94 → 9.52 s for
distinct clients; partial totals were 11.09 → 10.94 s and 11.17 → 10.71 s.
The evidence for a batch gain is less consistent than for reduced allocation
volume.

### Allocation volume and memory

[Raw counters](benchmarks/mathlib-eq-allocations.json). Separate glibc
instrumentation, one process per row and executable. The counts and
requested GB are cumulative, not resident memory. Allocation volume fell
on every workload while peak RSS was essentially unchanged.

| Workload | Allocation calls (millions) | Requested GB | Peak RSS MiB |
|---|---:|---:|---:|
| M31 cold | 11.9 → 11.1 | 0.52 → 0.48 | 46 → 46 |
| M31 session | 13.5 → 12.7 | 0.64 → 0.60 | 48 → 48 |
| M31 pair | 27.1 → 25.6 | 1.17 → 1.10 | 92 → 91 |
| M31 partial | 17.8 → 16.9 | 0.78 → 0.73 | 96 → 97 |
| M42 cold | 36.0 → 33.1 | 1.57 → 1.42 | 85 → 85 |
| M42 session | 39.2 → 36.3 | 1.84 → 1.70 | 102 → 102 |
| M42 pair | 54.2 → 50.8 | 2.32 → 2.15 | 171 → 171 |
| M42 partial | 56.1 → 52.6 | 2.44 → 2.27 | 232 → 232 |
| M52 cold | 104.0 → 98.6 | 4.45 → 4.18 | 206 → 207 |
| M52 session | 111.1 → 105.6 | 5.04 → 4.76 | 216 → 216 |
| M52 pair | 133.2 → 127.2 | 5.72 → 5.41 | 366 → 366 |
| M52 partial | 158.4 → 151.9 | 6.76 → 6.43 | 530 → 530 |

### Invalid evidence and recovery

[Two paired M62 batches](benchmarks/mathlib-eq-m62.json) took 40.05 →
37.52 s and 40.70 → 39.00 s. `WrongPoint` and `WrongWitness` had identical
rejections before and after (temporary paths replaced by `$MATHLIB` in the
saved records). Recovery of `LocalQuotientAPI` retained 2,936 proposals and
2,914 independently replayed headers. `OuterAPI` and `RatioAPI` each reused
2,926 proposals and reinstated 1,850 and 1,826 headers respectively.

### Editor

[Live editor data](benchmarks/mathlib-eq-editor.json), median elapsed
seconds over four server pairs with swapped CPU assignments. The next
edit waited for both diagnostics. Identical versions and diagnostics were
returned, including the invalid edit and its repair. The first two runs
overlap other jobs; the last two have much lighter load.

| Client | Open | Same text | Add binder | Edit literal | Invalid | Repair |
|---|---:|---:|---:|---:|---:|---:|
| M31 | 1.764 → 1.516 | 0.015 → 0.027 | 0.202 → 0.126 | 0.137 → 0.123 | 0.078 → 0.072 | 0.121 → 0.133 |
| M42 | 5.222 → 5.064 | 0.046 → 0.060 | 0.353 → 0.339 | 0.309 → 0.313 | 0.267 → 0.241 | 0.336 → 0.305 |
| M52 | 14.771 → 14.957 | 0.108 → 0.090 | 0.856 → 0.815 | 0.716 → 0.694 | 0.572 → 0.526 | 0.720 → 0.726 |

These measurements do not show a consistent editor speedup. The change
reduces collisions during normalization, not discovery, linking or the cost
of retaining compiler state. Further warm-check work should measure those
costs separately rather than increasing the table size.
