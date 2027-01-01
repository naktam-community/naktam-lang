# Incremental module linking

Repeated local edits took 6.5–14.7% less time in the [longer batch
measurements](#repeated-edits). This is an edit optimization, not a
consistent cold speedup. It trades additional resident memory in sessions
for less lexical resolution work. See [shared program snapshots](SHARED-PROGRAMS.md)
for the follow-up on checkpoint memory.

[Batch source reuse](BATCH-SOURCES.md) skips an unchanged link. In its
M52 repeated-edit measurements, discovery and linking still took 70–71 ms
when only the entry changed. At `f15aa11` the linker copied all the
imported parse trees, ran lexical qualification again for each, and
copied the resulting items a second time into the program.

## Design before implementation

First move the linker's item vector into the program. Keep duplicate,
constructor, recursion, signature and input checks on the complete ordered
list. Then test whether caching module qualification can save additional
work. Never memoize a typing judgment or skip independent replay.

* Key a successful qualification by the current parse, module namespace,
  full local name map and exact alias-to-export maps. Include negative
  lookups: adding an export or changing a re-export target must matter.
  Do not conflate embedded and workspace sources. Keep cache occupancy
  bounded per parse even when contexts change.
* Still traverse the graph, enforce access, order, cycle/depth checks,
  bind import patterns, rebuild direct dictionary visibility, exports,
  references, artifacts and source units. Do not reuse entry resolution or
  workspace modules with symbolic input processing. Run lifting on the
  newly assembled item list, never a cached, already lifted body.
* Every clone must have the same spans as a fresh resolution at the new
  file base. Test shifted locations, different order, malformed imports,
  binder shadowing, generated declarations, failures and repairs against
  fresh linking. A cached failure must not supply an old diagnostic.

Reviewed [TRUST](../crates/verify/TRUST.md), [AUDIT](../crates/kernel/AUDIT.md),
the resolver, artifact preparation and threading, and the existing checked
location walk. These are untrusted frontend transformations. No changes to
kernel rules, replay inputs, the frozen interface or disk authority.

## Decision

The [linker](../crates/db/src/project.rs) now hands its assembled items
to `elaborate_linked` by value. The standalone elaborator still rejects
unlinked imports and exports. A first experiment with just this move
lowered allocation calls from 132.07 to 131.33 million for a five-entry
M52 session (original, repeat, binder, literal, distinct client). In a
second experiment, adding qualification reuse lowered the link phase for
the two edits from 40/34 ms to 28/27 ms but raised peak RSS from 399 to
423 MiB. Those are exploratory single runs with allocation instrumentation.

Filling the same slots for one-shot checks increased cold M52 peak RSS
from 211,780 to 235,836 KiB with no opportunity for reuse. Single-entry
CLI commands therefore use `DiskProject::single()`. The policy controls
storage only. Sessions use one [qualification slot](../crates/db/src/project/qualification.rs)
per parsed module, plus one lazy parse per referenced embedded module per
database. A workspace parse depends on the source text; replacing a parse
replaces its slot. Embedded sources come only from the built-in table and
never from a workspace claiming a similar name.

The slot is published once, after successful `Resolver::items`, and
contains neither export expressions nor input lifting. Two workers might
resolve different scopes against the same parse. Each uses its own result
on a miss; the first published value wins only the storage opportunity.
Every reader compares namespace, the entire name map and all alias maps.
A changed scope falls back to resolution, even if that means repeated
misses until the next parse. A changed imported **body** need not affect
its consumer's spelling if all exported targets stay identical. The new
body is still in the program and checked normally.

A hit clones the resolved items and applies the signed difference in
file bases. The [checked shift walk](../crates/elab/src/relocate.rs) is
shared with the [verifier](../crates/verify/src/session/relocate.rs);
its implementation is unchanged. Failure discards the private copy and
runs fresh resolution. The ordinary resolver starts and finishes a
successful item walk outside local binders. It can therefore still
resolve the current export expressions starting from the original scope.
Inline definitions, export sites, dictionaries and generated artifact
adapters are not restored from the slot.

## Validation

`entry_edits_move_imports_without_requalifying_them` first failed with
three item walks for a comment inserted in the entry. Now it needs only
one and the first imported span still moves by eight bytes. Additional
controls compare the complete `Bundle` and editor `Analysis` against
linking with qualification reuse off, including changed alias targets,
open imports, disappearing exports, shifted UTF-8 sources, reordered
modules, generated constructors, hidden binders, patterns, block bindings,
transitive input lifting, changed output selectors and invalid proofs.

The optional release `naktam-db` test `linked_series` accepts a path list
in `CENSUS_SERIES` and optional library root `CENSUS_MATHLIB`. On 27
entries it matched fresh one-shot requirements and complete bundles.
The table counts files running item resolution / total files. This is not
a count of files read or of proofs checked.

| Client | First | Same | Either edit | Restore | Second client | Back to first | Insert value | Replace with function |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| M31 | 34/34 | 0/34 | 1/34 | 1/34 | 19/52 | 1/34 | 35/35 | 2/35 |
| M42 | 88/88 | 0/88 | 1/88 | 1/88 | 1/88 | 1/88 | 2/89 | 2/89 |
| M52 | 146/146 | 0/146 | 1/146 | 1/146 | 4/138 | 146/146 | 2/147 | 2/147 |

The spikes on M31 and M52 are the [source retirement policy](BATCH-SOURCES.md#implementation-and-regression):
when imports drop out, the **following** check starts a new database.
The existing verifier session is independent of that reset.

`tests/check-graphs.py` agreed with fresh checking on 72 rows including
18 failures per replay mode. The baseline CLI matched diagnostics and
counts on default and verbose reduced batches. The [live file and lock
mutation test](BATCH-SOURCES.md#checks) matched all 21 entries including
ten failures in each mode. Three alternating reduced checks of
`tests/transport.nk` and `naktam-pkgs/main.nk` matched outputs.

`tests/check.py --cache --batch --jobs 6` passed on the isolated [M68
snapshot](benchmarks/mathlib-link-inputs.json): 1,088 modules in both
replay spellings (713 accepted, 367 expected rejections, eight known
limitations), 127 evaluations and all 13 original corpus hashes. The five
additional M69 modules in the linked input record also passed separately
in both modes, including rejection of `SwappedFactors` and twelve true
results from `RationalClient`. This was not a full run on the live checkout.

`production_series` passed for 15 release entries (M31/M42/M52 original,
binder, literal, restore and distinct client). It compares pre-erasure
state and executables across clean checking with copying substitution and
no reduction reuse, incremental validation, incremental execution and fresh
call-local replay. Its fresh project loaders complement the link-specific
differential above.

`nix develop --offline .#formal -c env RUST_TEST_THREADS=4 make verify`
passed, including the offline construction and interchange checks, kernel
boundary tests, audit of 2,047 Lean declarations, 8,203 Rust/Lean comparisons
and formatting. No Mathlib checkout is required for compiler verification.

## Release results

Before → after: `sources` (`f15aa11`) → `link`. Both use pinned M62
clients (`9466c9f`). Follow the [previous protocol](BATCH-SOURCES.md#release-results):
paired `tests/resources.py` measurements with `--timings --reduced` and no
disk proposals, rotating CPU assignments for repeated pairs. Other jobs
shared the machine. The serial cold checks, longer edit sessions and last
two editor pairs ran after compiler verification. `$SOURCES`, `$LINK` and
`$MATHLIB` stand for temporary paths in the raw data.

### Repeated edits

[Two paired sessions per client](benchmarks/mathlib-link-repeat.json).
Each starts with a cold check, followed by five cycles of an unchanged
check, edit 0 and edit 1. The first cycle adds a binder and edits its
literal. Subsequent cycles repeat the last file unchanged and switch
between the two variants. Median of ten entries per column, **milliseconds**.
D+L is discovery and linking combined within each entry.

| Client | Unchanged | Edit 0 | Edit 1 | D+L unchanged | D+L edit 0 | D+L edit 1 |
|---|---:|---:|---:|---:|---:|---:|
| M31 | 40.6 → 39.5 | 62.8 → 58.7 | 63.5 → 55.6 | 0.21 → 0.21 | 11.61 → 7.40 | 12.10 → 7.20 |
| M42 | 84.4 → 82.3 | 133.6 → 119.6 | 131.0 → 113.3 | 0.88 → 0.84 | 39.06 → 26.09 | 40.11 → 24.70 |
| M52 | 160.1 → 156.4 | 300.2 → 255.9 | 290.1 → 257.0 | 1.84 → 1.74 | 77.70 → 53.08 | 77.47 → 50.80 |

On M52, median link time alone dropped from 68.15 to 33.12 ms for edit 0
and 67.59 to 30.65 ms for edit 1. Discovery rose from roughly 10 to 20 ms
in both cases. The combined phase and end-to-end gains are therefore
smaller than the link-only change. Each link still copies and relocates
items, resolves exports and reconstructs the program's global tables.

### Short sessions and distinct clients

[Paired CLI samples](benchmarks/mathlib-link-time.json) in seconds.
Cold is median process wall time over three trials. Warm and local edit
columns are mean entry times from two four-entry sessions. Pair and partial
totals each measure a single process including shutdown. Do not infer a
throughput gain from a single process pair.

| Client | Cold | Unchanged | Add binder | Edit literal | Distinct-client pair |
|---|---:|---:|---:|---:|---:|
| M31 | 1.393 → 1.386 | 0.068 → 0.062 | 0.114 → 0.092 | 0.097 → 0.082 | 3.217 → 3.411 |
| M42 | 4.117 → 4.166 | 0.123 → 0.123 | 0.225 → 0.174 | 0.165 → 0.157 | 6.499 → 6.463 |
| M52 | 8.228 → 10.846 | 0.155 → 0.219 | 0.347 → 0.371 | 0.336 → 0.323 | 16.029 → 15.383 |

| Client | Pair: second | Insert value | Replace with function | Partial total |
|---|---:|---:|---:|---:|
| M31 | 1.650 → 1.799 | 0.096 → 0.115 | 0.493 → 0.598 | 1.770 → 2.287 |
| M42 | 2.142 → 2.002 | 0.305 → 0.197 | 2.180 → 1.559 | 6.926 → 5.867 |
| M52 | 2.713 → 2.476 | 0.416 → 0.409 | 4.278 → 4.155 | 16.706 → 13.277 |

[Serial cold checks](benchmarks/mathlib-link-serial.json), median of three
alternating `tests/check-speed.py --reduced --runs 3` trials per binary on
CPUs 8–11 without profiling. Output matched. Only the item move applies;
these fresh processes cannot benefit from module reuse.

| Client | Wall seconds | CPU seconds |
|---|---:|---:|
| M31 | 0.879 → 0.880 | 0.873 → 0.874 |
| M42 | 2.604 → 2.546 | 2.586 → 2.529 |
| M52 | 7.110 → 7.189 | 7.067 → 7.145 |

The shorter runs overlapped verification. M52's paired cold, unchanged
and binder times regressed, whereas the longer post-verification sessions
favored the new build. The M31 pair and partial totals were also slower.
The serial cold results show little change. The more reproducible result
is the reduction in the number of files requiring lexical resolution.

### Memory, verification reuse and recovery

[Separate glibc counters](benchmarks/mathlib-link-allocations.json), one
process per workload per binary. Requested bytes are cumulative. Retaining
qualified syntax and embedded parses costs about 24 MiB of additional peak
RSS on M52 batches. The non-batch checks avoided this increase. Nine
disjoint projects in the previous source-retirement stress test peaked at
27,300 KiB before and after.

| Workload | Allocation calls (millions) | Requested GB | Peak RSS MiB |
|---|---:|---:|---:|
| M31 cold | 11.14 → 11.10 | 0.482 → 0.479 | 46.9 → 46.9 |
| M31 session | 12.50 → 12.42 | 0.568 → 0.558 | 53.1 → 59.0 |
| M31 pair | 25.61 → 25.58 | 1.092 → 1.087 | 96.2 → 103.9 |
| M31 partial | 16.84 → 16.76 | 0.721 → 0.711 | 101.3 → 107.0 |
| M42 cold | 33.14 → 33.05 | 1.424 → 1.417 | 85.1 → 85.4 |
| M42 session | 35.67 → 35.46 | 1.601 → 1.580 | 115.2 → 127.6 |
| M42 pair | 50.65 → 50.55 | 2.121 → 2.112 | 184.5 → 196.8 |
| M42 partial | 52.39 → 52.17 | 2.218 → 2.196 | 245.4 → 258.1 |
| M52 cold | 98.59 → 98.40 | 4.176 → 4.159 | 206.4 → 206.7 |
| M52 session | 104.22 → 103.76 | 4.554 → 4.513 | 231.8 → 255.6 |
| M52 pair | 126.92 → 126.74 | 5.368 → 5.351 | 397.8 → 422.5 |
| M52 partial | 151.33 → 150.87 | 6.325 → 6.284 | 559.0 → 583.3 |

Hashes, header counts, proposals and kernel reinstatements matched across
binaries and counter runs for the same workloads. [Verifier reuse](OCCURRENCE-QUERIES.md#reuse-and-memory)
was unchanged. For example the M52 shift to an extra imported function
resolved only two files in the link test but reinstated **zero** kernel
headers in the partial-overlap benchmark because submitted binder IDs
changed. Lexical qualification does not establish binder identity.

[Two M62 batches](benchmarks/mathlib-link-m62.json) took 47.84 → 57.64 s
and 41.44 → 37.85 s under contention. `WrongPoint` and `WrongWitness` were
rejected identically. `LocalQuotientAPI` recovery retained 2,936 proposals
and 2,914 kernel headers. `OuterAPI` and `RatioAPI` each reused 2,926
proposals with 1,850 and 1,826 kernel headers respectively.

### Editor

[Live LSP runs](benchmarks/mathlib-link-editor.json), median seconds over
four pairs of language servers. The next edit waited for both responses.
Every version and diagnostic matched, including the bad edit and repair.

| Client | Open | Same text | Add binder | Edit literal | Invalid | Repair |
|---|---:|---:|---:|---:|---:|---:|
| M31 | 1.289 → 1.320 | 0.019 → 0.008 | 0.128 → 0.101 | 0.118 → 0.093 | 0.072 → 0.057 | 0.113 → 0.084 |
| M42 | 4.053 → 3.732 | 0.043 → 0.028 | 0.289 → 0.339 | 0.250 → 0.265 | 0.213 → 0.191 | 0.271 → 0.256 |
| M52 | 11.508 → 13.270 | 0.104 → 0.048 | 0.839 → 0.663 | 0.653 → 0.617 | 0.599 → 0.429 | 0.678 → 0.638 |

M31 and M52 local edit medians improved, but M42's binder and literal
edits slowed down, and M52 took longer to open. This is not a uniform
editor speedup.
