# Avoid repeating sparse substitution scans

The measurements below used a ready bit. The subsequent [occurrence
query change](OCCURRENCE-QUERIES.md) uses that bit for metavariables
and stores the complement of the occurrence set instead.

[Declaration-scoped reduction](DECLARATION-DEMANDS.md) reduced cold M52
checking to 8.99 s. In its 5 ms CPU profile 498 of 3,015 samples were in
`unaffected_by_subst::visit` itself. The [existing probe](SPARSE-SUBSTITUTION.md)
visits up to 128 nodes for each tentative skip, even when cloned applications
share the same arguments. Try a *negative* occurrence test on shared syntax.

## Design before implementation

Store a private machine word alongside the immutable argument vector. Zero
means unknown. For a complete scan of structurally flat applications, record
a ready bit and the union of local-ID buckets in **all** arguments, including
shadowed uses. No assumption of unique buckets. If a bit is missing, that ID
cannot occur. On a possible match, take the usual traversal. Never cache
an incomplete scan or claim that malformed spines can be skipped. Check the
current head separately: a head can change without changing its arguments.
Bound speculative work as before; previously scanned children may be reused.

Compute in core from draft syntax only. No public setter, user-provided
summarizer, serialization, cached scope or typing information. Reset before
all mutations and on detachment. Equality, debug printing, iteration and
export depend only on syntax. Publish a whole word atomically so read-only
workers can race to the same result. Do not alter substitution order, capture,
fresh IDs, reduction accounting, observations, proposals or replay.

Require a Lean absence lemma, independent review of representation and
mutation, copying controls and a failing sharing regression before switching
on the optimization. Measure the cost of a larger allocation against actual
cold, incremental and editor gains. Reject if the tradeoff is poor.

### Refinement: head changes

The first prototype retained a whole unchanged application, as in the old
probe. Test whether retaining unchanged **arguments** even when the head
changes saves more. Always substitute on the head. Preserve `map_children`'s
application flattening after substitution; in particular a local may turn
into a partial application. Never retain an empty application by accident.

## Implementation

[Formal review](SPINE-SUPPORT-REVIEW.md) · [Lean model](../formal/Naktam/SpineSupport.lean) ·
[Storage and probe](../crates/core/src/term/spine.rs) ·
[Substitution](../crates/kernel/src/normalize.rs)

The regression `substitution_recognizes_repeated_children_beyond_the_probe_budget`
failed before the change. Two occurrences of one 80-argument child forced
the old 128-node scan to give up and rebuild the outer spine. Now the
second occurrence reads its argument summary and the parent can stay shared.
The 128-node limit applies to newly visited syntax, not the logical size
of an already summarized subtree. It never changes reduction fuel.

On this 64-bit build, bit 63 marks completion. A local sets bit `id % 63`.
For example, locals 7 and 70 set the same bit: finding either prevents
skipping substitution for the other. The word says nothing about scope,
solved metas or the occurrence of a variable in the **head**. Replacing
`f` in `f a b` with `g` can retain `[a, b]`, but replacing it with `g x`
produces `g x a b`. Compared with retaining only whole applications, this
refinement reduced allocation calls on a preliminary M52 run from 105.9 M
to 104.0 M and requested bytes from 4.52 to 4.45 GB.

The enclosing allocation now contains one extra word, even for executable
spines that do not use the draft substitution probe. Relaxed atomic access
is sufficient because no other payload is published. Every mutable borrow
clears the word, even with unique ownership. An alias of a shared vector
keeps its original contents and summary. Detached vectors start unknown.
No user, proposal decoder or compiler pass can install a summary.

## Validation

Tests cover shadowed IDs, collisions, concurrent readers, alias detachment,
in-place changes, appends, partial scans, malformed spines, changed heads,
case arms, annotations and dependent products. Warmed and then edited terms
must agree with copying substitution on both results and the fresh cursor.
The corrupt-submission suite now also compares the exact diagnostic with
sharing disabled for substitution.

`tests/check-graphs.py` matched 72 clean outcomes per mode, including 18
failures, with default and cache-backed reduced batches. A comparison with
the previous release also matched errors and reuse counts in default and
verbose reduced mode. `tests/check-speed.py` matched output on three
alternating reduced trials of `tests/transport.nk` and `naktam-pkgs/main.nk`.

A separate temporary release build checked every positive skip decision by
walking **all** arguments with `Term::any`, without a budget or summaries,
looking for the exact ID, empty spines and nested heads. The M31, M42 and
M52 cold reduced checks passed at least 0.3 M, 1.2 M and 4.6 M comparisons
respectively (reported in increments of 100,000). This independently checks
the probe, not the correctness of the underlying substitution. No shadow
checks or test controls are present in the measured binaries.

`nix develop --offline .#formal -c env RUST_TEST_THREADS=4 make verify`
passed, including construction workflows, interchange, isolated kernel,
frozen surface and read inventories, the 1,965-declaration Lean audit and
8,203 Rust/Lean comparisons.

The 15-input release `production_series` test passed (three workloads,
each API, two edits, restore and a second client). Clean full checking
used copying substitution and disabled reduction reuse. The independent
incremental validation and execution paths matched its pre-erasure state;
a separate fresh replay matched the executable.

The full Mathlib `9466c9f` suite passed with `tests/check.py --cache --batch
--jobs 6` in private cache and state directories: 1,053 modules in default
and reduced replay (686 accepted, 359 expected rejections and 8 known
limitations), 121 evaluations and 13 unchanged original corpus hashes.

In a separate snapshot of the in-progress M63 changes, both replay spellings
passed on the four new or changed library modules and six `m63/` fixtures.
All three invalid controls were rejected and `NumericalClient` evaluated
to six `True` values. This supplemental run is not a full M63 suite.

## Measurements

Compare the [previous declaration-scoped implementation](DECLARATION-DEMANDS.md)
(`scoped`) to occurrence summaries (`mask`). Both builds include the earlier
per-call and scoped changes on top of `0992e68`; raw data identifies the
binaries by digest. Use the [same protocol](REDUCTION-REUSE.md#release-measurement-method)
with a separate archive of Mathlib `9466c9f`, `check --reduced --timings`,
no proposal persistence, paired processes on rotating disjoint CPU sets
and separate glibc counter runs. Other work shared this machine. Compare
paired numbers within this experiment, not across runs.

### Cold latency without profiling

[Alternating trials](benchmarks/mathlib-mask-serial.json) used
`taskset -c 8-11` with `tests/check-speed.py --reduced --runs 3` and a
`Mathlib` mapping. Fresh processes checked the three API files in turn
under lighter load, without `--timings`. Output matched; in the saved
record `$MATHLIB`, `$SCOPED` and `$MASK` replace the temporary checkout
and executable paths. All three clients improved on every pair.

| Client | Median wall seconds | Median CPU seconds | Wall decrease |
|---|---:|---:|---:|
| M31 RationalAPI | 0.945 → 0.834 | 0.941 → 0.831 | 11.7% |
| M42 EqualityAPI | 2.696 → 2.472 | 2.686 → 2.462 | 8.3% |
| M52 PolynomialAPI | 8.540 → 7.231 | 8.506 → 7.201 | 15.3% |

### Paired CLI latency and reuse

[Raw timings](benchmarks/mathlib-mask-time.json), seconds before → after.
Cold is median process time over three checks. Unchanged and edits are
mean entry times from two four-entry sessions. Pair and partial-overlap
batches are single trials. Cold medians fell by 11%, 12% and 16% on the
three clients. For M52, median elaboration fell from 6.17 to 5.23 s and
independent replay from 3.85 to 3.53 s. Unchanged checks were slightly
slower; do not infer an across-the-board speedup.

| Client | Cold | Unchanged | Add binder | Edit literal | Distinct-client pair |
|---|---:|---:|---:|---:|---:|
| M31 | 1.814 → 1.615 | 0.068 → 0.076 | 0.084 → 0.096 | 0.082 → 0.089 | 3.606 → 3.230 |
| M42 | 5.165 → 4.559 | 0.175 → 0.191 | 0.210 → 0.215 | 0.170 → 0.200 | 5.612 → 7.104 |
| M52 | 10.770 → 9.069 | 0.217 → 0.236 | 0.345 → 0.330 | 0.319 → 0.314 | 13.628 → 10.638 |

| Client | Pair: second | Insert value | Replace with function | Partial total |
|---|---:|---:|---:|---:|
| M31 | 1.911 → 1.798 | 0.145 → 0.131 | 0.751 → 0.595 | 2.815 → 2.109 |
| M42 | 1.849 → 2.258 | 0.234 → 0.330 | 1.697 → 2.209 | 5.502 → 7.272 |
| M52 | 3.847 → 2.427 | 0.412 → 0.405 | 4.262 → 3.702 | 14.303 → 12.277 |

M42's distinct and partial batches were slower in the single paired run.
[Two repeats](benchmarks/mathlib-mask-repeat42.json) under lighter load
with swapped CPU assignments reversed this: pairs took 4.49 → 4.15 s and
4.35 → 3.88 s; partial totals took 4.52 → 4.12 s and 4.51 → 4.05 s.
Unchanged entries still cost 2–3 ms more. The single batch samples are
sensitive to contention.

Input hashes, header and reuse counts matched across binaries and counter
runs. The [previous reuse table](DECLARATION-DEMANDS.md#cli-latency-and-reuse)
applies unchanged. For example, M52 reuses 2,648 proposals / 2,629 kernel
headers unchanged, 2,647 / 2,629 on either edit and 2,476 / 2,285 in the
second distinct client. A binder shift in an unrelated import still changes
2,640 / 2,629 into 2,640 / 0; no argument summary can reinstate a header.

### Allocation volume and memory

[Raw allocation runs](benchmarks/mathlib-mask-allocations.json), one per
process type. Calls and requested GB are cumulative over all entries; peak
RSS is not. Calls and requested bytes fell throughout. Peak RSS did **not**
uniformly improve: in particular the M52 cold process used about 10 MiB
more, and partial overlap about 13 MiB more. The extra word on live spines
is a space cost even where substitution never uses it.

| Process | Allocation calls (millions) | Requested GB | Peak RSS MiB |
|---|---:|---:|---:|
| M31 cold | 12.4 → 11.9 | 0.54 → 0.52 | 46 → 46 |
| M31 session | 14.1 → 13.5 | 0.66 → 0.64 | 48 → 48 |
| M31 pair | 28.4 → 27.1 | 1.21 → 1.17 | 92 → 91 |
| M31 partial | 18.6 → 17.8 | 0.80 → 0.78 | 95 → 96 |
| M42 cold | 37.4 → 36.0 | 1.60 → 1.57 | 88 → 85 |
| M42 session | 40.6 → 39.2 | 1.88 → 1.84 | 101 → 102 |
| M42 pair | 56.2 → 54.2 | 2.37 → 2.32 | 172 → 171 |
| M42 partial | 58.1 → 56.1 | 2.49 → 2.44 | 230 → 232 |
| M52 cold | 108.2 → 104.0 | 4.54 → 4.45 | 197 → 207 |
| M52 session | 115.4 → 111.1 | 5.13 → 5.04 | 206 → 216 |
| M52 pair | 147.3 → 133.2 | 6.18 → 5.72 | 371 → 366 |
| M52 partial | 164.6 → 158.4 | 6.90 → 6.76 | 517 → 530 |

### Invalid evidence and recovery

[Two additional M62 batches](benchmarks/mathlib-mask-m62.json) exercised
`LocalQuotientAPI`, `WrongPoint`, `WrongWitness`, recovery and two distinct
clients. Both versions rejected the bad evidence with identical diagnostics
(absolute library path replaced by `$MATHLIB` after comparison). Recovery
retained 2,936 proposals and 2,914 kernel headers. Batch totals fell from
70.38 to 57.84 s and from 79.02 to 50.89 s, but individual failures could
be slower. These runs overlapped heavy verification jobs and are intended
as correctness controls, not speed estimates.

### Live editor

[Four paired stdio trials](benchmarks/mathlib-mask-editor.json), median
seconds before → after. Send each edit after both servers have published
the preceding diagnostics. Diagnostics and versions matched throughout.
The first two pairs ran under particularly high concurrent verification
load. Opening M52 improved but some smaller cases and unchanged edits
were slower. There was no consistent improvement to warm editing.

| Client | Open | Same text | Add binder | Edit literal | Invalid | Repair |
|---|---:|---:|---:|---:|---:|---:|
| M31 | 2.677 → 2.850 | 0.022 → 0.039 | 0.230 → 0.318 | 0.250 → 0.253 | 0.137 → 0.211 | 0.244 → 0.331 |
| M42 | 8.211 → 7.764 | 0.080 → 0.067 | 0.544 → 0.548 | 0.410 → 0.525 | 0.419 → 0.340 | 0.450 → 0.556 |
| M52 | 27.923 → 22.613 | 0.145 → 0.204 | 1.406 → 1.288 | 1.282 → 1.231 | 1.262 → 0.879 | 1.381 → 0.925 |

### Remaining work

In another 5 ms M52 CPU sample the summary scan itself accounted for
91 of 3,105 samples (3%), compared with 498 of 3,015 (17%) for the old
probe. Compare proportions, not raw counts under different machine loads.
Reduction still appeared in 1,761 stacks and substitution in 468. The
next useful targets to profile are structural equality and free-variable
traversal. The new word is not a general equality, free-variable or
closure test, and it does not remove the cost of linking warm inputs.
