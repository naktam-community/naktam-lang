# Reusing reductions within a declaration

## Initial design

After [per-call reuse](REDUCTION-REUSE.md), M52 cold checking still took
10.80 s, including 6.50 s of elaboration and 4.01 s of replay. Calls such as
`defeq` still compute both sides in separate fuel supplies. Two distinct
normalizations of the same application discard even completed subcomputations
at the call boundary. Reproduce that with a storage-sharing regression.

Keep the resource accounting from per-call reuse. Transfer only the bounded
**table**, never fuel, into a new normalization within the same header. Keep
modes separate. Use complete structural keys and the existing strict depth,
fuel, fresh-allocation and manifest guards. Include root applications when
sharing across calls. Initially disable cross-call sharing while any
let substitution is active (refined below). Treat all bindings as
dependencies, including missing ones. End the scope before any
change in global meanings, layouts or rewrite rules. Throw away both mode
tables on any change of solution, including overwrites and dictionary defaults.

Open separate scopes for elaborating a signature or body and for replaying a
signature or body. No reuse between phases, submissions, headers or threads.
Do not enable across data, entry wiring, lowering, checkpoint restoration or
executable export. A seed snapshot always starts disabled. Session recording
already encloses an entire header including its misses. No public code can
supply tables to a kernel judgment, even through the trusted seed. No changes
to session eligibility, typing, conversion rules, cache serialization or fuel.

Prove a fixed-environment trace reuse lemma and unchanged observations before
implementation. Compare to per-call controls on changed contexts, invalid
evidence, clean and edited clients. Keep only if the release results warrant it.

## Refinement: fixed local contexts

The first conservative prototype forced the per-call path for all nonempty
let maps. It saved about 9% of cold M52 allocations (117 M calls vs 129 M)
but a single elapsed comparison was inconclusive. Local blocks can do many
conversions after a binding is established. Use one scope per **unchanged**
let environment within the same declaration. Clear on every insertion,
removal and restoration instead of guessing from key sets or length. Audit
all accesses. Continue to use only the strict replayable traces; no reuse
of exhausted or effectful top-level results.

## Implementation and checks

[Pre-implementation review](DECLARATION-DEMANDS-REVIEW.md) ·
[Lean model](../formal/Naktam/DeclarationDemands.lean) ·
[Reducer](../crates/kernel/src/normalize.rs) ·
[Checker scope](../crates/verify/src/normalize.rs)

`two_normalizations_share_only_inside_a_declaration` initially failed:
two calls rebuilt the alias application's argument spine. They now share
that storage until the scope ends. Each call still starts with 4,096 steps.
It takes the appropriate table out of the scope while executing, then puts
it back. A nested call in the same mode cannot use the outer call's live
table. With a populated relevant literal cache, take the call-local path.
The limit is 64 buckets × 2 entries per mode, allocated lazily. This bounds
entries, not retained bytes. In an exploratory allocation run 256 buckets
reduced M52 calls from 108.2 M to 105.5 M but increased requested bytes
from 4.54 to 4.72 GB. The smaller table also used less memory on M31/M42.

`Checker::item` brackets formation or checking and dictionary resolution.
The `Solutions` wrapper exposes read-only map access; `assign` invalidates
before writing. `Kernel::declaration` independently brackets formation or
classifier, signature comparison and body checking. Each scope drops its
tables on success or diagnostic. Local substitutions use invalidating
writers in both phases. The [access inventory](../crates/verify/tests/definition_access.rs)
tracks the raw maps and scope field. Production kernel seeds use `snapshot`,
which omits all such storage. A caller using the low-level `Normalize` trait
outside verification must leave sharing disabled or maintain the same
invariants. No result from such a caller can populate kernel replay.

The new regressions cover equal-sized let replacements, restoration and
pop, seed isolation, new and replaced metavariable solutions, both orders
of computation and law simplification, error cleanup and near-exhaustion
under a deeper or more expensive caller. Mutated submissions must give the
same diagnostic with scoped, call-local and fully disabled reduction reuse.
`DeclarationDemands.reuse` proves the resource and observation implication
for the model, not correctness of Rust scoping or the reducer itself.

A temporary release build recomputed every hit with reduction reuse
recursively disabled, at the actual caller's depth and remaining fuel. It
compared the complete result, remaining fuel, peak depth, fresh cursor and
empty-cache conditions. M31/M42/M52 cold checks passed at least 50,000 /
170,000 / 430,000 such comparisons respectively (reported at intervals of
10,000). This checks the optimization against ordinary reduction, not the
soundness of that reduction. Measured builds have no such instrumentation.

`tests/check-graphs.py` matched clean checks on 72 entries per mode
(default and reduced with disk proposals), including 18 failures. The
same graph sequence matched the per-call binary on exact diagnostics and
reuse counts in default and verbose reduced batches. `tests/check-speed.py`
matched output for `tests/transport.nk` and `naktam-pkgs/main.nk` (`d1a11c2`)
over three alternating reduced trials per executable.

The release `production_series` differential passed on 15 linked inputs:
API, binder insertion, literal edit, restoration and second client for each
of M31, M42 and M52. Clean full checking disabled all demand reuse and used
copying substitution. Incremental validation and full checking matched
that pre-erasure state. A separate fresh kernel replay with only per-call
reuse produced the same executable as the scoped run.

`nix develop --offline .#formal -c env RUST_TEST_THREADS=4 make verify`
passed, including construction and interchange tests, isolated kernel and
boundary checks, the 1,930-declaration Lean audit and 8,203 Rust/Lean cases.

With private XDG cache and state directories, `tests/check.py --cache
--batch --jobs 6` passed all 1,053 modules in default and reduced replay:
686 positive, 359 expected rejections, 8 known limitations. All 121
evaluations and the 13 original corpus hashes matched. No Mathlib files
were changed by this work.

## Release measurements

Compare the [per-call baseline](REDUCTION-REUSE.md#release-measurement-method)
(`demand`) with `scoped` using the same paired protocol. Both versions are
built on `0992e68`; the baseline includes the per-call changes, **not**
just that commit. Raw records identify each executable by SHA-256. Mathlib
is a temporary archive of `9466c9f`, so concurrent checkout changes cannot
affect test selection or timings. Use `tests/resources.py` workloads,
`check --timings --reduced` without proposal persistence. Run both versions
on separate groups of four CPUs, rotating assignments. Other jobs shared
the machine. Compare within pairs, not with elapsed times from earlier runs.

### CLI latency and reuse

[Raw timings](benchmarks/mathlib-scoped-time.json), seconds before → after.
Cold is median wall time over three processes. Unchanged, add binder and
edit literal are mean per-entry times over two sessions. Each pair and
partial graph ran once, so small changes are inconclusive.

| Client | Cold | Unchanged | Add binder | Edit literal | Distinct-client pair |
|---|---:|---:|---:|---:|---:|
| M31 | 1.499 → 1.073 | 0.056 → 0.056 | 0.070 → 0.071 | 0.065 → 0.067 | 3.287 → 2.569 |
| M42 | 3.898 → 3.055 | 0.122 → 0.122 | 0.144 → 0.140 | 0.133 → 0.134 | 5.636 → 4.749 |
| M52 | 10.633 → 8.994 | 0.236 → 0.234 | 0.345 → 0.353 | 0.324 → 0.326 | 15.479 → 13.600 |

Cold checks took 28%, 22% and 15% less time respectively. Most of the M52
improvement came from elaboration (median 6.38 → 5.15 s), with a smaller
gain in independent replay (3.81 → 3.55 s). Warm checks and edits were
nearly unchanged. In the new M52 unchanged run, discovery and linking alone
took 74 ms against 30 ms for elaboration and 53 ms for replay.

| Client | Pair: second | Insert value | Replace with function | Partial total |
|---|---:|---:|---:|---:|
| M31 | 1.712 → 1.379 | 0.093 → 0.088 | 0.516 → 0.446 | 2.162 → 1.647 |
| M42 | 1.687 → 1.525 | 0.220 → 0.208 | 1.699 → 1.542 | 5.941 → 5.035 |
| M52 | 4.169 → 3.926 | 0.434 → 0.391 | 4.652 → 4.278 | 16.333 → 14.250 |

Input hashes and proposal / kernel reuse counts matched between releases
and across timing and allocation runs. In particular, inserting an unrelated
function still shifts submitted binder identities and invalidates kernel
reuse. The faster fallback is still fresh replay.

| Client | Unchanged | Either edit | Pair: second | Insert value | Replace with function |
|---|---:|---:|---:|---:|---:|
| M31 | 662 / 647 | 661 / 647 | 650 / 357 | 650 / 647 | 650 / 0 |
| M42 | 1776 / 1755 | 1775 / 1755 | 1766 / 65 | 1766 / 1755 | 1766 / 0 |
| M52 | 2648 / 2629 | 2647 / 2629 | 2476 / 2285 | 2640 / 2629 | 2640 / 0 |

### Allocations and peak memory

[Separate counter runs](benchmarks/mathlib-scoped-allocations.json), before
→ after. Calls and requested GB are cumulative for an entire process,
including the first entry. They decreased in every workload. M52 cold
requested 23% fewer bytes but peak resident memory barely changed. The
process still retains live declarations, sources and checkpoints.

| Process | Allocation calls (millions) | Requested GB | Peak RSS MiB |
|---|---:|---:|---:|
| M31 cold | 17.1 → 12.4 | 0.85 → 0.54 | 46 → 46 |
| M31 session | 18.7 → 14.1 | 0.97 → 0.66 | 48 → 48 |
| M31 pair | 36.7 → 28.4 | 1.81 → 1.21 | 92 → 92 |
| M31 partial | 24.0 → 18.6 | 1.18 → 0.80 | 95 → 96 |
| M42 cold | 46.3 → 37.4 | 2.27 → 1.60 | 88 → 88 |
| M42 session | 49.5 → 40.6 | 2.55 → 1.88 | 101 → 101 |
| M42 pair | 67.1 → 56.2 | 3.23 → 2.37 | 172 → 172 |
| M42 partial | 69.0 → 58.1 | 3.35 → 2.49 | 231 → 230 |
| M52 cold | 128.7 → 108.2 | 5.87 → 4.54 | 197 → 197 |
| M52 session | 136.2 → 115.4 | 6.47 → 5.13 | 207 → 206 |
| M52 pair | 172.3 → 147.3 | 7.73 → 6.18 | 371 → 371 |
| M52 partial | 189.6 → 164.6 | 8.56 → 6.90 | 518 → 517 |

### M62 and failed edits

[Two paired batches](benchmarks/mathlib-scoped-m62.json) without phase
profiling took 42.49 → 39.85 s and 42.69 → 39.34 s. Both versions rejected
`WrongPoint` and `WrongWitness` with identical errors (checkout path
replaced by `$MATHLIB` after comparison). `LocalQuotientAPI` recovered with
2,936 proposal and 2,914 kernel hits. `OuterAPI` and `RatioAPI` retained
2,926 proposals and independently reinstated 1,850 and 1,826 headers.

Both errors took longer in both batches, about 0.6 vs 0.4 s. In a
[follow-up with phase timings](benchmarks/mathlib-scoped-failures.json),
a fresh `LocalQuotientAPI` was followed by five repetitions of the two
errors and recovery, twice with swapped CPU assignments. Median elapsed
milliseconds across ten samples went the other way: 670 → 449 for
`WrongPoint`, 655 → 593 for `WrongWitness`, 644 → 641 for recovery.
Even discovery and linking varied considerably. Neither error reached
kernel replay. There is no reliable speed conclusion for these failed edits.

### Editor

[Four paired stdio trials](benchmarks/mathlib-scoped-editor.json) follow
[the live editor protocol](CHECK-EXPORT.md#live-editor-results). Each
server receives the next edit when it publishes diagnostics. Both versions
returned identical diagnostics and versions. Median seconds before → after:

| Client | Open | Same text | Add binder | Edit literal | Invalid | Repair |
|---|---:|---:|---:|---:|---:|---:|
| M31 | 2.623 → 2.028 | 0.017 → 0.029 | 0.150 → 0.143 | 0.130 → 0.128 | 0.077 → 0.072 | 0.130 → 0.125 |
| M42 | 7.184 → 6.697 | 0.051 → 0.079 | 0.375 → 0.393 | 0.352 → 0.300 | 0.265 → 0.294 | 0.316 → 0.359 |
| M52 | 20.067 → 16.548 | 0.080 → 0.099 | 0.738 → 0.869 | 0.717 → 0.821 | 0.562 → 0.566 | 0.802 → 0.785 |

Opening improved, but some edits, especially on M52, were slower. The faster
server can be editing while the other is still opening. For a second
[comparison](benchmarks/mathlib-scoped-editor-sync.json), wait for **both**
servers before timing each next request. These two pairs also ran under
lighter load. M52 mean opening improved from 13.66 to 10.99 s. Binder
insertion took 671 → 691 ms and literal edits 599 → 567 ms. Identical text
(69 → 71 ms) normally avoids rechecking altogether. Do not infer a general
editor latency improvement from the faster cold checks.

## Remaining costs

In a separate M52 CPU stack sample at 5 ms intervals, 1,696 of 3,015 samples
included reduction (1,079 in the checker and 617 in the kernel). 600 samples
included substitution. These are overlapping stack counts, not exclusive
times. Fresh-ID-generating reductions, changes of local interpretation and
large non-spine results still limit sharing. Further cold work should target
term traversal and rebuilding, not reuse across a changed environment. For
warm latency, measure linking and checkpoint handling separately from
normalization.
