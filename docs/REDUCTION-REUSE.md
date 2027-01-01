# Repeated demands within a single normalization

This is the per-call baseline. The [follow-up](DECLARATION-DEMANDS.md)
shares eligible results between calls within one declaration. A later
[index refinement](DEMAND-INDEX.md) changes how candidates are selected.

## Design

A 5 ms CPU stack sample of cold `PolynomialAPI` on `0992e68` attributed
2,603 samples to reduction, including both the elaborator and independent
kernel. The same applications can occur repeatedly in arguments, products,
and again after beta. Normalize the first occurrence normally; try to reuse
its result on subsequent demands. This is **not** head-only conversion:
changing when a normal form is required risks changing a budget-limited
rejection, a cache write or the fresh IDs visible to a later header.

Scope the table to one private `Fuel` and therefore one mode and one
immutable environment during one synchronous call. No sharing even between
`nf` calls, no global keys, and no user-visible cache option. An index is
only a candidate: compare the entire input structurally, including names,
IDs, annotations and arguments. Keep bounded slots and avoid deep copies.
Rebuild on collisions. The first execution has already contributed any
observations, including misses, to the same header's read set.

Store only a computation with a positive remaining budget, no depth cutoff,
no comparator sub-budget, no fresh allocation and no literal-cache effects.
Require positive slack after charging exactly the saved cost on a hit.
Record the maximum depth reached relative to the root; require every visit
to fit at the new depth and propagate the peak even through nested hits.
Otherwise take the regular path. No fuel reset, change to binder opening,
logical rules, or shortcut from type equality to a typing judgment.

Prove the replay of ordinary reduction traces with changed initial fuel and
depth in Lean, review the Rust refinement and add differential controls
before enabling the optimization. Compare exact outputs, budgets, fresh IDs,
manifest caches, dependency tracking, failures and edits, including negative
controls. Retain the change only if it improves actual release workloads.

## Implementation

[Review before implementation](REDUCTION-REUSE-REVIEW.md) ·
[Lean trace model](../formal/Naktam/Demand.lean) ·
[Rust reducer and regressions](../crates/kernel/src/normalize.rs)

The profile above contained 3,401 samples. Of those, 1,812 included reduction
in the checker and 791 in the kernel environment. Without reuse, reducing a
list of two identical applications of an alias to `head` constructs two
independent argument spines. `repeated_demands_share_a_completed_reduction`
failed its storage check before the change. It now checks that the two
results share a spine **and** that both pay the full cost.

`Fuel` owns a lazily allocated table of 64 buckets with two entries each.
Only nested applications headed by a constant participate. The bucket
uses the name length and last byte, arity, and shallow tags from the first
and last arguments. None is evidence of equality. Check both candidates
by `Term` equality, not pointer identity, hash, conversion or equality of
printed types. Distinct inputs in the same bucket are ordinary misses.
Store results only for costs of at least two steps and only for heads that
are constants or locals (spine clones share immutable storage). Evict the
older entry on insertion. This bounds entry count, not transitive bytes.

For example, when the first demand consumes 12 steps and visits at most
4 levels below its root, a hit requires **more than** 12 steps left and
`depth + 4 < 96`. Subtract 12, and account for that peak even in an
enclosing candidate. An equality at either boundary falls back. On an
ordinary evaluation isolate the local peak, then merge it into the caller's
peak even when nothing can be saved. Mark enclosing traces ineligible on
entry to the special list-comparator budget. A completed trace leaves the
fresh cursor unchanged. Both the relevant literal caches must stay empty
in law mode; computation only consults its own. This conservative policy
may disable reuse for an entire warm manifest environment.

The frozen surface adds private `Demand`, the two `Fuel` fields, the depth
and bucket constants and the ordinary `compute` method. In the raw-map
inventory only the method names of the existing definition and family
membership tests changed. Neither the kernel API nor the public `Normalize`
hooks accept a table, key, trace or result. No CLI option changes checking.

## Validation protocol

`testing::without_reuse` disables the table recursively on the calling
thread in test builds. `repeated_demands_preserve_cutoffs_effects_and_observations`
compares 2 modes × 9 depths × 24 budgets × 5 terms against that control,
including a nested hit near depth exhaustion, capture, literal cache writes,
transport and colliding names. Compare the result, remaining budget, peak,
cursor, literal cache and body/layout read sets. The mutation suite compares
exact failures with reuse disabled. Experimental list batching must not
supply a depth trace; only an actual batch excludes its enclosing trace.
The visit counter includes the lookup on a hit. This preserves the existing
no-batch accounting comparison between the experimental and ordinary runs.

A separate temporary instrumented CLI build recomputed **each** hit with
reuse disabled, starting with the actual remaining steps and depth. It
compared result terms, cost and absolute peak and asserted an unchanged
fresh counter and empty relevant caches. Cold reduced checks succeeded
on M31, M42 and M52 with at least 70,000, 200,000 and 500,000 comparisons
respectively (counters reported in multiples of 10,000). This is an
implementation differential, not an independent proof of the reducer.
No instrumentation is in the measured releases.

The release `production_series` differential passed on 15 linked inputs:
the API, binder insertion, literal edit, restoration and distinct client
for each of M31/M42/M52. Fresh full verification used copying substitution
**and** disabled reduction reuse. Incremental validation and full replay
matched its pre-erasure checkpoints. Executables also matched fresh replay.
`tests/check-graphs.py` matched 72 outcomes including 18 failures per mode;
a separate baseline comparison of the same generated edits matched exact
errors and hit counts in default and verbose reduced batches.

`nix develop --offline .#formal -c env RUST_TEST_THREADS=4 make verify`
passed, including compiler, construction, interchange and isolated kernel
tests, frozen boundary inventories, the 1,928-declaration Lean audit and
8,203 Rust/Lean cases. Separate release checks of `tests/transport.nk` and
`naktam-pkgs/main.nk` (`d1a11c2`) produced identical output across three
alternating trials per executable.

Mathlib `tests/check.py --cache --batch --jobs 6` with private temporary
cache/state passed all 1,053 modules in both default and reduced replay:
686 accepted, 359 expected rejections, 8 known limitations. All 121
evaluations and all 13 original corpus hashes matched. No source fixture or
manifest changed for this optimization.

## Release measurement method

The [previous release](CHECK-EXPORT.md) is `0992e68`; Mathlib is `9466c9f` (through M62).
Use the same `cargo build --release --locked -p naktam-cli` in the pinned
Nix development shell. Compare with Mathlib's `tests/resources.py` as in the
[graph measurements](GRAPH-PERFORMANCE.md#reproduction), `check --timings
--reduced` without disk proposals. Start the versions together on disjoint
CPU sets 0–3 and 4–7 and rotate assignments across repetitions. Other
verification jobs shared this machine. These are local measurements, not
estimates of worst-case behavior or a speed guarantee on other workloads.

### CLI timing and reuse

[Raw timings](benchmarks/mathlib-demand-time.json), seconds before → after.
Cold is median process wall time across three fresh checks. Session times
are mean per-entry elapsed seconds from two four-entry processes. Pairs and
partial batches are single observations; small changes are inconclusive.
All hashes of client inputs and counts of proposal/kernel hits matched
between versions and across timing and allocation runs.

| Client | Cold | Unchanged | Add binder | Edit literal | Distinct-client pair |
|---|---:|---:|---:|---:|---:|
| M31 | 2.618 → 1.533 | 0.080 → 0.052 | 0.109 → 0.068 | 0.107 → 0.065 | 5.229 → 3.152 |
| M42 | 6.166 → 3.853 | 0.130 → 0.128 | 0.160 → 0.151 | 0.150 → 0.142 | 8.974 → 5.730 |
| M52 | 18.625 → 10.798 | 0.262 → 0.246 | 0.447 → 0.368 | 0.431 → 0.344 | 27.611 → 14.875 |

M52 cold median elaboration fell from 12.23 to 6.50 s and kernel replay
from 6.12 to 4.01 s. This does not eliminate repeated work between calls or
across passes. On unchanged M52 the kernel took only 65 ms of 246 ms;
discovery and linking together already take around 72 ms. For M42 the
unchanged timings barely moved. No CLI result is a cached judgment.

| Client | Pair: second | Insert value | Replace with function | Partial total |
|---|---:|---:|---:|---:|
| M31 | 2.528 → 1.652 | 0.121 → 0.091 | 0.765 → 0.523 | 3.580 → 2.118 |
| M42 | 2.465 → 1.739 | 0.226 → 0.226 | 2.389 → 1.722 | 11.008 → 6.049 |
| M52 | 8.529 → 4.172 | 0.467 → 0.454 | 7.390 → 4.690 | 27.298 → 16.072 |

Counts are proposals / independently reinstated headers. Replacing the
unrelated value by a function shifts submitted binders, so the kernel still
replays the affected imports afresh. These are the same counts as in the
[previous comparison](CHECK-EXPORT.md#cli-results).

| Client | Unchanged | Either local edit | Pair: second | Insert value | Replace with function |
|---|---:|---:|---:|---:|---:|
| M31 | 662 / 647 | 661 / 647 | 650 / 357 | 650 / 647 | 650 / 0 |
| M42 | 1776 / 1755 | 1775 / 1755 | 1766 / 65 | 1766 / 1755 | 1766 / 0 |
| M52 | 2648 / 2629 | 2647 / 2629 | 2476 / 2285 | 2640 / 2629 | 2640 / 0 |

### Allocation volume and memory

[Raw counters](benchmarks/mathlib-demand-allocations.json) from one separate
run of each workload using Mathlib's glibc allocation counter. Ignore the
instrumented timings. Calls and requested GB are cumulative per process;
peak RSS is not. A session includes its cold first entry. M52 allocates
about half as many bytes, but much of the peak memory is still needed for
live source, terms and checkpoints, especially for different clients.

| Process | Allocation calls (millions) | Requested GB | Peak RSS MiB |
|---|---:|---:|---:|
| M31 cold | 29 → 17 | 1.27 → 0.85 | 46 → 46 |
| M31 session | 32 → 19 | 1.45 → 0.97 | 48 → 48 |
| M31 pair | 59 → 37 | 2.60 → 1.81 | 92 → 92 |
| M31 partial | 38 → 24 | 1.70 → 1.18 | 96 → 96 |
| M42 cold | 79 → 46 | 3.52 → 2.27 | 88 → 88 |
| M42 session | 83 → 50 | 3.82 → 2.55 | 101 → 101 |
| M42 pair | 108 → 67 | 4.81 → 3.23 | 172 → 172 |
| M42 partial | 110 → 69 | 4.91 → 3.35 | 231 → 231 |
| M52 cold | 239 → 129 | 11.07 → 5.87 | 225 → 198 |
| M52 session | 249 → 136 | 11.85 → 6.47 | 225 → 207 |
| M52 pair | 328 → 172 | 15.06 → 7.73 | 371 → 371 |
| M52 partial | 332 → 190 | 15.36 → 8.56 | 517 → 517 |

### M62: failed edits and recovery

[Two additional paired batches](benchmarks/mathlib-demand-m62.json) used
`check --reduced --batch --library Mathlib=…` on `tests/research/m62/`
clients, without profiling. Absolute checkout paths in the saved diagnostics
are replaced by `$MATHLIB` after exact comparison. The candidate was rebuilt
with `-p naktam-cli -p naktam-lsp` after the test-only observer adjustment;
the CLI binary hash differs from the other trials, but the `.text` section
is identical. Times varied considerably under load. The two complete
six-entry batches took 76.82 → 53.67 s and 53.28 → 31.30 s. The first
`LocalQuotientAPI` check improved in both pairs. Some individual later
entries did not. Both releases rejected `WrongPoint` and `WrongWitness`
with identical diagnostics, then rechecked `LocalQuotientAPI` with 2,936
proposal and 2,914 kernel hits. `OuterAPI` and `RatioAPI` retained 2,926
proposals and independently reinstated 1,850 and 1,826 headers respectively.

### Editor

[Live language server trials](benchmarks/mathlib-demand-editor.json) follow
[the previous stdio protocol](CHECK-EXPORT.md#live-editor-results): open,
send the same text, insert a binder, change the literal, send a deliberately
ill-typed edit, then repair it. Both versions returned identical diagnostics
and document versions. Times are mean seconds over two server pairs with
swapped CPU assignments, under heavy concurrent verification load. They
should not be compared directly to the CLI trials. Opening benefited most;
identical text, which normally avoids checking altogether, was slower in
these samples. Not every edit improved.

| Client | Open | Same text | Add binder | Edit literal | Invalid | Repair |
|---|---:|---:|---:|---:|---:|---:|
| M31 | 5.356 → 3.191 | 0.018 → 0.022 | 0.214 → 0.182 | 0.198 → 0.173 | 0.091 → 0.099 | 0.198 → 0.174 |
| M42 | 14.522 → 9.090 | 0.059 → 0.094 | 0.545 → 0.545 | 0.471 → 0.390 | 0.399 → 0.315 | 0.476 → 0.401 |
| M52 | 45.652 → 27.126 | 0.107 → 0.115 | 1.574 → 1.119 | 1.496 → 1.033 | 0.830 → 0.706 | 1.535 → 0.985 |
