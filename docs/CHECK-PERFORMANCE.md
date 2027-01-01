# Checking performance

For current profiling, batch checking and measured editor-style edits see
[Check sessions](CHECK-SESSIONS.md). For release `check` and live language
server comparisons, see [export validation](CHECK-EXPORT.md),
[batch source query reuse](BATCH-SOURCES.md),
[incremental module linking](MODULE-LINKING.md),
[shared program snapshots](SHARED-PROGRAMS.md),
[editor signature links](EDITOR-SIGNATURES.md),
[shared editor rows](EDITOR-ROWS.md) and
[shared hover text and completions](EDITOR-DISPLAY.md). For cold
normalization results, see [repeated demands](REDUCTION-REUSE.md),
[declaration-scoped reuse](DECLARATION-DEMANDS.md),
[argument occurrence summaries](SPINE-SUPPORT.md),
[reduction candidate selection](DEMAND-INDEX.md),
[free-variable and metavariable queries](OCCURRENCE-QUERIES.md),
[shared application heads](SHARED-HEADS.md) and
[retaining inert heads](INERT-HEADS.md).

For the separate experiment on unnecessary argument evaluation and
duplicated function bodies, see [Demand during conversion](DEMAND.md).

The M24 performance work follows the M23 fraction-arithmetic milestone in the
separate Mathlib repository. Checking large concrete rational theorems had become
expensive even with an optimized compiler.

## Finding

A temporary profile separated import linking, elaboration, and independent
kernel replay. For `Numbers/RationalProducts.nk`, elaboration took 59.481 seconds
and replay took 24.281 seconds. Elaborating the concrete `divideFractions`
wrapper accounted for 40.275 seconds of the elaboration time. These exploratory
measurements included temporary timing instrumentation.

Capture-avoiding substitution checks two conditions before renaming a binder.
The binder body must contain the substitution target, and the replacement must
contain a free occurrence of that binder. The earlier implementation scanned the
replacement first. In these field applications, the replacement can be a large
law record, while many binder bodies contain no occurrence of the target.

The optimization evaluates the target-occurrence test first. An absent target
then avoids a traversal of the replacement. Both predicates are read-only and
return the same Boolean values in either order. The condition for renaming, the
fresh-name allocation, and the resulting substitution are unchanged.

## Scope

The production change is in `crates/kernel/src/normalize.rs`, in the shared
substitution implementation used by elaboration and replay. There is no new
cache, shortcut accepting evidence, or change to logical rules. Depth and fuel
limits are unchanged. Temporary profiling instrumentation is excluded from the
committed compiler.

Two direct regressions cover an absent target with a large replacement, actual
capture, fresh binder identities, lambda shadowing, and the distinct domain and
range scopes of a dependent product. Existing budget, beta-reduction, forged
submission, and formal cross-check tests remain part of verification.

## Reproducing measurements

`tests/check-speed.py` compares two executables against successful source files.
Each sample starts a new process. The runner alternates the first executable
between trials, records wall and child CPU time, verifies successful exits and
identical diagnostic output, and writes executable hashes, source hashes, raw
samples, and medians to an optional JSON report. Benchmarking does not require
Mathlib unless its files are explicitly supplied.

Build both executables with the same release profile and toolchain. Use the
same source checkout and library mapping for both.

```sh
python3 tests/check-speed.py \
  --before /tmp/naktam-before --after /tmp/naktam-after \
  --source ../naktam-mathlib/Numbers/RationalProducts.nk \
  --source ../naktam-mathlib/tests/research/m23/Client.nk \
  --library Mathlib=../naktam-mathlib --runs 3 \
  --output /tmp/naktam-check-speed.json
```

Add `--reduced` to select reduced replay. The full correctness harness exercises
both replay spellings, invalid-evidence controls, known replay limitations,
client evaluations, and the original corpus hashes separately from timing.

## Verification

On December 24, 2026, full `nix develop .#formal -c make verify` passed in an
isolated compiler worktree based on revision
`f184f489d8b9cec64ed3a63e8f48258e2a96ff3f`. This includes the workspace Rust
suite, integration and construction checks, independent kernel boundary tests,
the Lean audit and regressions, formatting checks, and agreement on all 8,109
Rust/Lean cross-check cases. The direct kernel suite passed all nine tests,
including the two new substitution regressions.

The separate Mathlib suite at revision
`bb355de` passed all 128 modules in default and reduced replay. It preserved
45 invalid-evidence rejections, five existing replay limitations, thirteen client
evaluations, and all thirteen original corpus hashes. The optimized run took
170.802 seconds under concurrent development load. The preceding M23 validation
took 586.560 seconds in a different run. These suite durations are not a
controlled before-and-after benchmark.

Both benchmark executables were built from the same committed compiler revision
using the release profile and the same Nix toolchain. The candidate includes the
substitution predicate-order change. Production instrumentation was removed
before building it.

| Executable | SHA-256 |
|---|---|
| Baseline | `cb48fa4f500bd2f94c4dd0ab323f41c7cb1c704343541a912497785e52a54099` |
| Candidate | `9122453e212f0e95fd1c24df2debcc2a3b01a61a2353c591b69d4aecf535e589` |

## Broader workload checks

The smaller family, transport, and record-pattern examples did not show a
consistent slowdown. Their process startup times were roughly 0.08 to 0.13
seconds. A package example initially measured 11% slower during concurrent
verification. A nine-trial follow-up after verification completed measured
median times of 1.512 seconds before and 1.457 seconds after, a 1.04x speedup.
The initial result was not reproduced.

The M22 rational client had median times of 43.673 seconds before and 16.285
seconds after over three trials. The M23 rational client had medians of 137.407
and 16.401 seconds, an 8.38x speedup. These client trials overlapped other
verification work. They confirm useful gains on those workloads, with additional
variation from machine load. The final quiet comparison below supplies the
headline measurement.

## Final measurements

After the other verification jobs finished, three alternating trials of the
rational product module gave median wall times of 76.333 seconds before and
7.142 seconds after, a **10.69x speedup**. Every process exited
successfully and both executables produced identical output.

The raw samples, executable and source hashes, commands, and the package
follow-up are preserved in [the benchmark record](benchmarks/M24-check-speed.json).
The record also preserves the earlier mixed-load trials and labels them
separately. No CPU pinning or fixed clock frequency was applied. The final
comparison ran after this task's other verification jobs completed and supports
a workload-specific improvement, with no claim of the same factor for every
Naktam program.

The benchmark runner was smoke-tested for alternating samples, reduced flags,
JSON recording, changed output, nonzero checker exits, and invalid trial counts.
