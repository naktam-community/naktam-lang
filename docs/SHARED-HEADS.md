# Sharing application heads

Sharing application heads cut median cold wall time by 12–14% on the three
[release clients](#release-measurements), without changing which judgments
were replayed. Warm CLI results were mixed.

## Before implementation

On `9e1add9`, one fresh M52 `check --timings --reduced` run spent 3.466 s
in elaboration, 2.500 s in independent replay and 0.125 s in discovery
and linking combined. CPU samples every 2.5 ms included term drop glue in
486 of 2,569 stacks, term cloning in 374 and string cloning in 245.
Counts overlap and are not measurements of head copying alone. Individual
headers differ widely; `Mathlib.Analysis.RealProduct.mul` took 312 ms
in elaboration in that run.

P10 [shared argument vectors](SHARED-SPINES.md). A clone of a draft or
executable application still allocates a box and recursively copies the
head (often a named constant or local). Test replacing just that box with
an immutable `Arc` edge. Use `Arc::make_mut` before writes and
`Arc::unwrap_or_clone` on consuming paths. Preserve argument order and
multiplicity, fresh allocations, fuel, every comparison, syntax query,
cache key and the pre-erasure admission boundary. Never use storage
identity as a lookup, equality or typing rule. Keep the codec's tag and
operand order, including rejection of malformed or residual syntax.

This is a trusted representation change. Require [review](SHARED-HEADS-REVIEW.md)
and formal checks before implementation. Require clone isolation tests,
fresh and incremental differentials, independent replay, rejection and
construction regressions before adoption. Compare allocation traffic,
peak memory and end-to-end timings: extra atomic operations and larger
allocations for fresh heads may cost more than they save.

## Implementation and controls

`Term<P>::App` now takes an `Arc<Self>` head rather than `Box<Self>`;
Rust callers constructing raw terms must use `Arc::new` instead of
`Box::new`. `Term::app`, `split`, `named`, the language and serialized
operand order are unchanged. Head sharing applies to draft and final
syntax. No head is interned by name. Callers with a shared head and
different arguments still compute each application separately.

A first prototype that changed only ownership reduced M52 allocation
calls from 98.40 to 88.73 million in a single instrumented cold check,
but mutable substitution would detach even constant heads. The second
step keeps `Const` and non-target `Local` heads in both substitutions.
Arguments are still substituted in order unless the existing independent
argument test proves them unchanged. No check of a term's type or its
reducibility follows from the new predicate. Empty spines retain the old
fallback. Borrowed substitution still flattens a replacement application;
owned substitution still delegates capture and malformed cases.

Before the representation change, the draft clone identity assertion in
`application_head_shares_across_clones_and_extension` failed. The tests
now check reuse across cloning and extension, independent head edits with
warm argument summaries, residual rejection, executable isolation, and
two occurrences of a capturing lambda head requiring **two** fresh IDs.
Changing only the head of a previously admitted signature, leaving its
arguments shared, must be rejected just like fresh replay. The successful
checkpoint must remain usable afterwards.

### Artifact compatibility

For each pinned client, run two separate CLI processes with `check
--reduced --batch --cache` and private XDG state and cache directories
per executable and client. Compare the **multiset of complete proposal
object bytes**, not filenames or receipts, between runs and builds. All
matched. The compiler fingerprint still separates the caches. No cache
files were moved between compilers or treated as replay results.

| Client | Objects | Total bytes | Headers loaded in second process |
|---|---:|---:|---:|
| M31 | 46 | 2,691,450 | 659 |
| M42 | 115 | 7,318,006 | 1,765 |
| M52 | 176 | 16,452,876 | 2,637 |

### Differential validation

* The 15-entry release `production_series` check used clean copying
  substitution with reduction reuse disabled, warm validation, warm
  execution and fresh call-local replay. It compared pre-erasure proposals,
  binders, diagnostics and executable outputs. Both fixed-head shortcuts
  are disabled by the test-only copying control, not by a production flag.
* All 18 complete editor reports matched `9e1add9` byte-for-byte.
  All 18 [overlap and distinct-client reports](EDITOR-ROWS.md#correctness-controls)
  matched fresh analysis, including the binder shift. The generated CLI
  graph tests matched fresh checking on 72 entries per mode. The baseline
  release matched 21 live source and lock changes per mode, including ten
  failures. `tests/transport.nk` and `naktam-pkgs/main.nk` matched outputs.
* The isolated [M78 snapshot](benchmarks/mathlib-hover-inputs.json) passed
  `tests/check.py --cache --batch --jobs 6` with private XDG directories:
  1,145 modules in both replay modes (760 accepted, 377 intended rejections
  and eight known limitations), 136 evaluations and all 13 original hashes.
  The five [additional M79 modules](benchmarks/mathlib-heads-inputs.json)
  passed separately in both modes, including rejection of `AdjacentOnly`
  and `[True, True]` for `ComputationClient`. Only these five files and
  their new manifest entries differed. This was not a combined M79 run.
* Offline `make verify` passed in the formal shell with four Rust test
  threads, including construction and interchange, kernel surface and
  access inventories, 2,052 audited Lean declarations and 8,203 agreeing
  Rust/Lean cases. The final audit includes the explicit fixed-head lemma
  in addition to the two pre-implementation checks.

## Release measurements

Arrows compare `9e1add9` (`hover`) → shared application heads (`heads`)
using the same Mathlib clients at `9466c9f`, with disk proposals disabled.

### Cold checks

[Serial cold checks](benchmarks/mathlib-heads-serial.json) used
`tests/check-speed.py --reduced --runs 3` after the compiler and Mathlib
suites. These are medians of three fresh processes per build, alternating
on CPUs 8–11. The host was not dedicated. Command outputs matched.

| Client | Wall seconds | CPU seconds | Wall time saved |
|---|---:|---:|---:|
| M31 | 0.897 → 0.771 | 0.890 → 0.765 | 14.0% |
| M42 | 2.560 → 2.260 | 2.539 → 2.242 | 11.7% |
| M52 | 7.363 → 6.353 | 7.320 → 6.311 | 13.7% |

[Separate cold profiles](benchmarks/mathlib-heads-phases.json) used
`--timings --reduced` after the editor measurements, with the same CPU
affinity and three alternating trials per build. Each column is a median
in milliseconds; the medians do not sum to the serial wall measurements.

| Client | Elaboration | Independent replay | Link | Export |
|---|---:|---:|---:|---:|
| M31 | 481.6 → 427.1 | 262.8 → 225.8 | 59.2 → 53.5 | 5.6 → 4.8 |
| M42 | 1332.8 → 1147.9 | 987.0 → 836.4 | 73.1 → 66.6 | 11.2 → 10.1 |
| M52 | 4107.4 → 3394.9 | 2961.9 → 2420.5 | 93.6 → 88.2 | 24.3 → 21.3 |

Both major phases got faster on all three clients. M52 spent 17% less
time in elaboration and 18% less in replay. These are fresh checks, not
hits on a previous kernel environment.

### Allocation traffic and reuse

[Separate glibc measurements](benchmarks/mathlib-heads-allocations.json),
one process per build and workload. Requested GB are cumulative and
include the new size of reallocations. The four-entry session includes
the initial check. Peak RSS is a process high-water mark, not a total.

| Workload | Allocation calls (millions) | Requested GB | Peak RSS MiB |
|---|---:|---:|---:|
| M31 cold | 11.103 → 8.618 | 0.4787 → 0.4121 | 46.7 → 46.7 |
| M31 session | 12.236 → 9.522 | 0.5415 → 0.4684 | 51.8 → 51.1 |
| M31 pair | 25.463 → 19.657 | 1.0766 → 0.9166 | 99.2 → 98.0 |
| M31 partial | 16.617 → 13.149 | 0.6981 → 0.6063 | 102.7 → 102.5 |
| M42 cold | 33.047 → 24.743 | 1.4165 → 1.1850 | 85.4 → 82.4 |
| M42 session | 34.919 → 26.387 | 1.5328 → 1.2941 | 106.3 → 104.3 |
| M42 pair | 50.282 → 38.167 | 2.0879 → 1.7522 | 183.8 → 182.4 |
| M42 partial | 51.772 → 39.643 | 2.1608 → 1.8269 | 244.9 → 245.8 |
| M52 cold | 98.398 → 72.836 | 4.1593 → 3.4285 | 206.8 → 191.5 |
| M52 session | 102.625 → 76.445 | 4.4132 → 3.6627 | 239.3 → 223.5 |
| M52 pair | 126.185 → 93.832 | 5.3028 → 4.3746 | 394.6 → 388.2 |
| M52 partial | 150.018 → 112.795 | 6.2093 → 5.1587 | 555.4 → 549.9 |

Cold checks made 22–26% fewer allocation calls. M52 requested about
731 MB less and peaked 15 MiB lower. The M42 partial-overlap peak rose
slightly. The new representation still allocates fresh heads when an
application is constructed; atomic increments and detachment are not free.

All [proposal and kernel reuse counts](SHARED-PROGRAMS.md#memory-and-reuse)
matched across builds. For M52, the inserted value preserved 2,629 kernel
headers and replacing it with a function preserved **none**, even though
both edits restored 2,640 elaborator proposals. Storage identity never
establishes binder compatibility.

### Batch and partial-overlap controls

[Paired CLI trials](benchmarks/mathlib-heads-time.json), seconds, under
load. These include profiling and overlap with compiler tests. Cold is
median process time over three pairs. Same and edits are mean entry times
from two four-entry sessions. Pair and partial totals are single processes
including shutdown. Use the separate serial checks for cold comparisons.

| Client | Cold | Same | Add binder | Edit literal | Pair total | Partial total |
|---|---:|---:|---:|---:|---:|---:|
| M31 | 1.405 → 1.294 | 0.057 → 0.049 | 0.078 → 0.076 | 0.070 → 0.069 | 2.765 → 2.539 | 2.216 → 1.719 |
| M42 | 4.127 → 3.633 | 0.082 → 0.099 | 0.135 → 0.143 | 0.135 → 0.137 | 6.595 → 5.727 | 6.678 → 5.757 |
| M52 | 9.371 → 9.558 | 0.180 → 0.159 | 0.315 → 0.307 | 0.306 → 0.283 | 11.584 → 10.906 | 14.672 → 12.483 |

| Client | Pair: second | Insert value | Replace with function |
|---|---:|---:|---:|
| M31 | 1.488 → 1.561 | 0.109 → 0.089 | 0.583 → 0.362 |
| M42 | 2.073 → 1.812 | 0.246 → 0.236 | 2.073 → 1.783 |
| M52 | 2.281 → 1.977 | 0.482 → 0.380 | 4.264 → 3.494 |

Totals for distinct and partly overlapping clients fell in all three
samples, but M31's second client alone took longer. M42 warm and edit
times regressed and M52's paired cold median rose. These short runs
are noisy and do not establish uniform speedups.

### Editor sessions

[Editor trials](benchmarks/mathlib-heads-editor.json) followed the
[six-version protocol](EDITOR-SIGNATURES.md#reproduction) after verification,
with four alternating trials per build on CPUs 8–11. Entries are median
milliseconds to versioned diagnostics and median Linux `VmHWM` in MiB.

| Client | Open | Same text | Add binder | Edit literal | Invalid | Repair | Peak MiB |
|---|---:|---:|---:|---:|---:|---:|---:|
| M31 | 985.5 → 847.0 | 0.4 → 0.4 | 64.7 → 58.9 | 61.6 → 55.3 | 33.3 → 30.5 | 62.3 → 57.0 | 60.0 → 59.3 |
| M42 | 3099.7 → 2671.7 | 1.1 → 1.0 | 140.8 → 126.0 | 130.1 → 118.8 | 105.7 → 94.0 | 137.0 → 120.8 | 131.8 → 129.7 |
| M52 | 8997.6 → 7651.5 | 2.0 → 1.9 | 323.0 → 284.2 | 308.0 → 273.5 | 221.7 → 201.4 | 304.2 → 281.8 | 270.9 → 266.9 |

Open times fell 14–15%. On M52 the two valid edits saved 39 and 35 ms;
identical text was already handled in about 2 ms by the baseline.
[Separate glibc counter runs](benchmarks/mathlib-heads-editor-allocations.json)
covered one complete six-version session per build and client.

| Client | Allocation calls | Cumulative requested bytes | Peak RSS KiB |
|---|---:|---:|---:|
| M31 | 14,236,393 → 10,998,567 | 658,593,283 → 571,042,041 | 61,504 → 60,828 |
| M42 | 42,364,683 → 31,657,259 | 1,940,396,250 → 1,639,371,875 | 134,892 → 132,860 |
| M52 | 122,217,745 → 90,404,292 | 5,537,657,438 → 4,621,100,844 | 277,408 → 273,220 |
