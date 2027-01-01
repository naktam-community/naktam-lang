# Keeping unaffected arguments shared — design

This is the original bounded scan. The [follow-up](SPINE-SUPPORT.md)
retains completed occurrence summaries on shared arguments.

M52 spends most cold checking time in normalization. On the binder-stable
release the warm check still spends about 1.3 s exporting, including
normalizing types. P10 shares argument vectors until a write. However,
`subst_owned` enters every argument vector mutably, detaching shared storage
even when no local changes. Borrowed `subst` maps every argument anew.
The regression `substitution_retains_shared_unaffected_arguments` checks
that a substitution in one branch leaves the other branch's vector shared.

Before rebuilding an application subtree, look for the specified local
**anywhere** in the subtree, even in a shadowed position. Also look for
any application with an empty argument list or an application as head:
`map_children` can change those even without a substitution. A bounded
read-only scan that proves both are absent allows an exact clone (borrowed)
or no change (owned). If uncertain, use the usual traversal. The scan is
syntactic only, with no environment, side table, hash, cached answer,
unfolding, reduction step, metavariable solution or fresh allocation.
A node cap avoids quadratic searches when a local occurs late in a chain.
The implementation must not change lookup observations, allocation order
of binder identities, residuals, argument checking, or executable export.

## Profile and scope

A local 5 ms CPU sampler on a cold M52 `PolynomialAPI` check with the
binder-stable release found `reduce` on 3,275 and substitution-related
frames on 1,334 of 4,793 stacks. Inclusive counts overlap. The most
expensive elaborated definition was `Mathlib.Analysis.RealProduct.mul`
(2.73 s of 14.91 s elaboration). No sampling code is part of either release.

The implementation uses a 128-node probe per candidate `App`. The limit is
only a work bound on this optimization, not a new normalization budget.
The [formal review](SPARSE-SUBSTITUTION-REVIEW.md) covers the structural
identity argument and limits of the Lean model. The standalone kernel
regression failed on the original copying traversal. The test-only
`with_copying_substitution` disables both shortcuts, including recursion
from the existing borrowed reference control. Tests compare fresh cursors,
budget edge cases, malformed nested applications, annotations and a late
capture beyond the scan limit.

## Validation

`nix develop --offline .#formal -c env RUST_TEST_THREADS=4 make verify`
passed including workspace and construction tests, isolated kernel tests,
frozen surface and map-access checks, Lean audit (1,799 definitions and
theorems), all 8,203 Rust/Lean comparisons and formatting.

The release `production_series` differential uses a clean session with
both optimizations disabled on each input and one normal incremental
session. It compares proposals before erasure (including IDs, spans and
marks) and executables, then compares a third, independent direct replay
of the proposal without the session log. All 15 entries passed: for each
of M31/M42/M52, the API, added local, changed literal, original API again,
and second client from the Mathlib resource runner. To run on a subset,
set `CENSUS_LIBRARY` to `Mathlib=DIR` with an absolute directory and `CENSUS_SERIES`
to colon-separated absolute entry paths, then run `cargo test --release
--locked -p naktam-verify --lib production_series -- --ignored --nocapture`.

The Mathlib release suite using `tests/check.py --batch --cache --jobs 6`
in new private cache/state directories passed all 979 files in default and
reduced replay (634 accepted, 337 rejected, eight known limitations), all
111 client evaluations and 13 original corpus hashes. No source fixture or
expected result changed. 607.666 s elapsed with concurrent work; not a
controlled timing comparison. The batch comparison matched cold results
for both 72-entry batches, including invalid edits and repairs.

## Release comparison

Compare the binder-stable release (`bf17464d…`) with sparse substitution
(`5add4db5…`). [Timing](benchmarks/mathlib-sparse-time.json) and
[allocation](benchmarks/mathlib-sparse-allocations.json) trials are separate.
Use Mathlib `python3 tests/resources.py --naktam "$bin" --output trial.json`
with `--allocations` only for the latter, Linux x86-64 and glibc. As in
[the preceding comparison](BINDER-REPLAY.md), the two processes ran
concurrently on CPU sets 0–3 and 4–7, swapping sets across repetitions.
No persistent artifacts. Other verification jobs overlapped some trials.
Cold is median wall seconds of three new processes. The next three columns
are means of per-entry elapsed seconds over two four-step sessions; the
last column is one fresh-process two-client batch in wall seconds. Small
differences, especially in single samples, are not conclusive. Both stages
checked the same file hashes with the same reuse counts.

| Client | Cold | Unchanged | Add binder | Edit literal | Distinct-client pair |
|---|---:|---:|---:|---:|---:|
| M31 RationalAPI | 3.20 → 2.85 | 0.26 → 0.23 | 0.29 → 0.26 | 0.28 → 0.25 | 6.92 → 5.67 |
| M42 EqualityAPI | 7.15 → 6.33 | 0.58 → 0.53 | 0.61 → 0.55 | 0.58 → 0.55 | 10.53 → 9.13 |
| M52 PolynomialAPI | 25.55 → 19.81 | 1.66 → 1.57 | 1.88 → 1.74 | 1.88 → 1.71 | 38.83 → 30.34 |

In the three M52 cold runs, median elaboration fell from 15.87 to 11.89 s
and replay from 7.85 to 6.17 s. Median export did not improve (1.28 to
1.31 s). Export still took 1.17 s of the 1.57 s mean unchanged recheck:
normalizing the admitted types and building executable terms are still
required in that release. See [export validation](CHECK-EXPORT.md) for the
subsequent check-only improvement. No memoized conversion or exported
judgment is introduced.

Allocation counts are cumulative per process; peak RSS is not total
allocation volume. One separate run per workload and release using the
Mathlib glibc counter, under concurrent load. Ignore timings in that file.

| Process | Allocation calls (millions) | Requested GB | Peak RSS MiB |
|---|---:|---:|---:|
| M31 cold | 43 → 31 | 1.87 → 1.36 | 71 → 71 |
| M31 session | 54 → 39 | 2.39 → 1.81 | 83 → 83 |
| M31 pair | 90 → 64 | 3.95 → 2.83 | 145 → 145 |
| M42 cold | 117 → 85 | 5.21 → 3.82 | 189 → 189 |
| M42 session | 143 → 107 | 6.59 → 5.01 | 222 → 221 |
| M42 pair | 169 → 120 | 7.50 → 5.40 | 280 → 279 |
| M52 cold | 424 → 258 | 19.63 → 12.00 | 708 → 482 |
| M52 session | 509 → 326 | 23.99 → 15.58 | 708 → 549 |
| M52 pair | 631 → 369 | 28.74 → 17.05 | 768 → 768 |
