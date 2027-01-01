# Retaining inert heads during reduction

Retaining a known inert leaf saved 2.9 million allocations per cold M52
check. The [follow-up profiles](#cold-checks) show a modest cold wall-time
improvement, mainly in elaboration. Warm results were mixed.

## Design before implementation

A cold reduced M52 CPU profile on `6ba9c38` (2.5 ms sampling) put
786 of 2,129 stacks in elaborator reduction, 395 in replay reduction,
384 in term drop glue, 180 in string cloning and 108 in `transparent_body`.
These counts overlap. Two experiments with the bounded demand table were
not convincing: accepting one-step results changed M52 allocations from
72.84 M to 72.69 M and accepting local heads instead gave 71.63 M. Leave
both out. Do not change trace eligibility, eviction or matching.

The reducer already looks up a global body or a local let before arguments
for demand prediction. After reducing the arguments it reduces the head
from scratch. A missing global body (except compact zero) or missing let
makes the **leaf** inert: it does not make the application inert. Keep
that [immutable head](SHARED-HEADS.md) until full application dispatch.
Only if dispatch stays neutral with nonempty arguments can the result
retain that storage. Preserve all reads as sets, depth, budget, effects,
equations, extra arguments and malformed-input behavior. Test against the
previous traversal and retain only with measured benefit. Require a
[separate review](INERT-HEADS-REVIEW.md) before changing the reducer.

## Implementation and differential controls

The [prediction lookup](../crates/kernel/src/normalize.rs) distinguishes
an absent global from a [present compact definition](../crates/kernel/src/representation.rs).
Only a leaf known to be inert is borrowed after processing the arguments.
`Cow::Owned` is the ordinary path, including newly exposed applications
that must be flattened. A borrowed constant can still trigger a rewrite,
logical step, compact computation or primitive. Only after all dispatch
has declined can an application with arguments keep the original `Arc`.
The caller still gets the head alone when the argument vector is empty.
There is no new state in `Fuel`, `State`, the frozen kernel surface,
proposals or editor sessions. This changes neither checking nor syntax.

`inert_head_is_retained_only_while_unbound` failed the storage assertion
before implementation. It contrasts an absent global and local with a
new definition and let binding, and requires reduction of the argument in
both cases. `missing_body_does_not_skip_dispatch_or_the_head_visit`
checks compact successor, nil and zero, and uses empty spines at depth 95
to isolate the depth contribution of the leaf even with exhausted fuel.

In test builds `testing::without_reuse` also restores the full head visit.
`repeated_demands_preserve_cutoffs_effects_and_observations` compares
results, steps, peak depth, fresh cursor, manifest contents and observed
body/layout keys under both modes, nine depths, 24 budgets and eight
inputs. New inputs include a missing head with a manifest-producing
argument, a rigid local with a capturing argument and compact successor.

### Release controls

* On Mathlib clients from `9466c9f` the [six editor versions](EDITOR-SIGNATURES.md#reproduction)
  for each client gave 18 complete `Analysis` reports byte-identical to
  `6ba9c38` (debug rendering, same paths). All 18 [overlap and distinct-client
  reports](EDITOR-ROWS.md#correctness-controls) matched fresh analysis,
  including the binder shift, with unchanged reuse counts.
* `tests/check-graphs.py` agreed with fresh checks on 72 entries per mode.
  The previous release also matched diagnostics and reuse on 72 batch
  entries (18 failures) and 21 live same-path source and lock changes (ten
  failures) per mode. `tests/transport.nk` and `naktam-pkgs/main.nk` gave
  identical reduced checking outputs.
* Two cache-backed CLI processes per client and build with separate private
  XDG directories per build/client gave identical multisets of proposal
  bytes (46, 115 and 176 objects). The second processes loaded 659, 1,765
  and 2,637 headers respectively. This is an artifact compatibility test,
  not permission to use stored proposals as replay results.
* The isolated [M79 snapshot](benchmarks/mathlib-heads-inputs.json) ran as
  **one combined suite** with `tests/check.py --cache --batch --jobs 6`
  and private XDG directories. All 1,150 paths matched in default and
  reduced replay (764 accepted, 378 intended rejections, eight known
  limitations). All 137 evaluations and 13 original corpus hashes matched.
  Total elapsed time under load: 557.269 s.
* The release `production_series` differential passed 15 entries. Clean
  execution used copying substitution and no demand or inert-leaf reuse;
  compare against warm validation, warm execution and direct call-local
  replay of each resulting submission. The check includes the pre-erasure
  terms, not just the final executable.
* `nix develop --offline .#formal -c env RUST_TEST_THREADS=4 make verify`
  passed, including construction and interchange, kernel boundary and
  surface checks, the 2,056-declaration audit and 8,203 agreeing Rust/Lean
  cases. A release rebuild after the test-only additions had different
  symbol metadata but matched the measured executable byte-for-byte after
  stripping symbols and the build ID. All measurements used the original
  unstripped binaries recorded in the JSON files.

## Measurements

Arrows compare `6ba9c38` (`heads`) → this reducer (`inert`). Release CLI,
Mathlib `9466c9f`, disk proposals disabled. M31, M42 and M52 refer to
`RationalAPI`, `EqualityAPI` and `PolynomialAPI`. Use `CLIENT_PAIRS` and
`session_paths` from Mathlib's `tests/benchmark.py` and `partial_paths`
from `tests/resources.py`. All processes kept independent reduced replay.

### Memory and reuse

[Separate glibc counter runs](benchmarks/mathlib-inert-allocations.json),
one process per binary and workload. Cumulative allocation sizes include
new sizes of reallocations. RSS is a process high-water mark. Session
includes the initial check plus identical source, binder and literal edits.

| Workload | Allocation calls (millions) | Requested GB | Peak RSS MiB |
|---|---:|---:|---:|
| M31 cold | 8.618 → 8.260 | 0.4121 → 0.3981 | 46.8 → 46.8 |
| M31 session | 9.522 → 9.138 | 0.4684 → 0.4533 | 51.1 → 51.2 |
| M31 pair | 19.657 → 18.899 | 0.9166 → 0.8865 | 98.1 → 98.0 |
| M31 partial | 13.149 → 12.710 | 0.6063 → 0.5890 | 102.5 → 102.5 |
| M42 cold | 24.743 → 23.884 | 1.1850 → 1.1507 | 82.7 → 82.5 |
| M42 session | 26.387 → 25.519 | 1.2941 → 1.2595 | 104.3 → 104.2 |
| M42 pair | 38.167 → 37.093 | 1.7522 → 1.7090 | 182.4 → 182.4 |
| M42 partial | 39.643 → 38.576 | 1.8269 → 1.7840 | 245.8 → 245.7 |
| M52 cold | 72.836 → 69.921 | 3.4285 → 3.3124 | 191.6 → 191.7 |
| M52 session | 76.445 → 73.499 | 3.6627 → 3.5454 | 223.3 → 223.2 |
| M52 pair | 93.832 → 90.630 | 4.3746 → 4.2469 | 388.2 → 388.1 |
| M52 partial | 112.795 → 109.268 | 5.1587 → 5.0171 | 550.0 → 550.1 |

Allocation calls declined in all 12 workloads. Cold checks made 3.5–4.2%
fewer calls; cold M52 requested 116 MB less in total. Peak RSS was nearly
unchanged. This reduces transient work, not the size of the retained
checkpoints. All [reuse counts](SHARED-PROGRAMS.md#memory-and-reuse)
matched. For example, the two partial-overlap edits on M52 still restored
2,640 proposals each but reused 2,629 and zero kernel headers respectively.

### Cold checks

[Initial unprofiled checks](benchmarks/mathlib-inert-serial.json) used
`tests/check-speed.py --reduced --runs 3` on CPUs 8–11 with alternating
fresh processes before the compiler and Mathlib suites. Median seconds;
outputs matched. The host was not dedicated.

| Client | Wall seconds | CPU seconds | Wall time saved |
|---|---:|---:|---:|
| M31 | 0.671 → 0.641 | 0.668 → 0.638 | 4.5% |
| M42 | 2.018 → 2.098 | 2.006 → 2.083 | -3.9% |
| M52 | 5.930 → 5.603 | 5.895 → 5.572 | 5.5% |

The first M42 median regressed. Early phase profiling also overlapped
heavy compilation and tests, so repeat after verification. These
[follow-up cold profiles](benchmarks/mathlib-inert-phases.json) used
five alternating fresh processes per binary per client, one at a time on
CPUs 8–11, `check --reduced --timings`. Median wall time in seconds and
individual phase medians in milliseconds. Do not add independent medians.

| Client | Wall s | Elaboration ms | Replay ms | Link ms | Export ms |
|---|---:|---:|---:|---:|---:|
| M31 | 0.702 → 0.684 | 401.6 → 373.6 | 213.8 → 217.5 | 50.0 → 48.2 | 4.5 → 4.8 |
| M42 | 1.979 → 1.937 | 1074.9 → 1017.3 | 770.7 → 756.8 | 62.0 → 60.7 | 9.8 → 9.9 |
| M52 | 5.665 → 5.433 | 3190.6 → 2984.9 | 2252.1 → 2220.4 | 80.4 → 78.1 | 20.3 → 20.0 |

Wall medians fell 2.5%, 2.1% and 4.1% respectively in this set. Elaboration
fell 5–7%, while replay changed by less than 2% in either direction. On
M52 the median wall saving was 232 ms and the elaboration saving 206 ms.
M31 replay was slightly slower. The allocation results and reduced
elaboration work justify keeping the change, not a claim of uniform speedup.

### Serial batches

[Follow-up batch trials](benchmarks/mathlib-inert-batch.json) ran one
process at a time on CPUs 4–5 after Mathlib finished, with compiler tests
still running on other CPUs. Three alternating sessions per build and two
alternating trials per build for each other workload. Median seconds. The
first four columns are entry times within the session. Pair and partial
are whole-process wall times. The next tables show component entries and
whole-process CPU seconds, respectively.

| Client | Initial | Same | Add binder | Edit literal | Pair total | Partial total |
|---|---:|---:|---:|---:|---:|---:|
| M31 | 0.806 → 0.800 | 0.031 → 0.031 | 0.047 → 0.048 | 0.047 → 0.044 | 1.994 → 1.896 | 1.283 → 1.297 |
| M42 | 2.328 → 2.257 | 0.064 → 0.059 | 0.094 → 0.092 | 0.086 → 0.088 | 3.645 → 3.735 | 3.832 → 3.760 |
| M52 | 7.071 → 6.618 | 0.128 → 0.130 | 0.215 → 0.211 | 0.195 → 0.198 | 8.814 → 8.609 | 10.584 → 10.142 |

| Client | Pair: second | Insert value | Replace with function |
|---|---:|---:|---:|
| M31 | 1.111 → 1.069 | 0.074 → 0.073 | 0.346 → 0.338 |
| M42 | 1.189 → 1.267 | 0.175 → 0.169 | 1.188 → 1.195 |
| M52 | 1.894 → 1.864 | 0.350 → 0.340 | 3.316 → 3.189 |

| Client | Session CPU | Pair CPU | Partial CPU |
|---|---:|---:|---:|
| M31 | 0.949 → 0.952 | 1.981 → 1.884 | 1.275 → 1.289 |
| M42 | 2.616 → 2.537 | 3.622 → 3.710 | 3.807 → 3.736 |
| M52 | 7.688 → 7.235 | 8.762 → 8.557 | 10.522 → 10.089 |

M52's initial entry saved 453 ms. Its distinct and partial totals fell by
205 and 442 ms. M42's pair and M31's partial total regressed. Warm and
edit results are mixed, with differences of at most 5 ms in these samples.
There is no reason for retaining an inert leaf to help a header restored
without normalization.

### Concurrent batch timing controls

[Concurrent trials](benchmarks/mathlib-inert-time.json), seconds. The two
builds ran together on separate CPU pairs (8–9 and 10–11, swapping sides)
while other tests ran. Cold is median wall time over three pairs; warm
and edits are mean entry times over two sessions; distinct-client and
partial-overlap totals are single process wall times including shutdown.

| Client | Cold | Same | Add binder | Edit literal | Pair total | Partial total |
|---|---:|---:|---:|---:|---:|---:|
| M31 | 1.453 → 1.360 | 0.059 → 0.060 | 0.084 → 0.086 | 0.083 → 0.079 | 3.614 → 3.034 | 2.083 → 2.175 |
| M42 | 4.121 → 3.889 | 0.115 → 0.154 | 0.168 → 0.216 | 0.154 → 0.188 | 7.877 → 7.371 | 8.625 → 6.167 |
| M52 | 12.757 → 11.358 | 0.207 → 0.309 | 0.354 → 0.389 | 0.321 → 0.475 | 15.883 → 17.743 | 17.740 → 19.609 |

| Client | Pair: second | Insert value | Replace with function |
|---|---:|---:|---:|
| M31 | 1.820 → 1.730 | 0.111 → 0.112 | 0.553 → 0.578 |
| M42 | 1.985 → 2.651 | 0.318 → 0.274 | 3.042 → 1.966 |
| M52 | 3.424 → 4.200 | 0.533 → 0.559 | 4.499 → 5.541 |

Cold times fell on all three clients here, but M42 and M52 warm and edit
times increased, as did the M52 distinct-client and partial totals. These
runs were sensitive to contention: even the two M52 literal edits on the
new build varied from 325 to 625 ms. Do not extrapolate from these samples.
