# P10 design: share immutable application spines

At this stage the head was still boxed. For the subsequent representation
change and cold comparison see [shared heads](SHARED-HEADS.md).

## Scope and motivation

Cold M52 on the pre-P9 release requested 78.7 GB cumulatively from glibc
and reached 1,073,904 KiB RSS. The arithmetic is in proofs as well as types.
Copying a `Term::App` currently duplicates the entire vector of arguments,
including nested calls. This happens even for immutable snapshots of the
same proposed, admitted and replayed declarations. Target these recursive
edges, not the syntax grammar or the judgment. Do not cache computation by
term identity: scope, mode, reduction fuel, fresh supply and environment
all matter, and proof erasure must remain downstream of replay.

## Proposed representation

Replace only the ordered argument vector of `Term<P>::App` with a shared
immutable sequence. Keep the head separate and preserve both phases, binder
metadata, all annotations, proof arguments and even malformed inputs. Use
safe Rust ownership (`Arc`); clone the handle, never grant mutable access to
shared storage. Mutating paths detach first (`Arc::make_mut`), consuming
paths unwrap unique storage or clone the sequence. No interior mutability,
weak references, pointer-based keys, global interner or serialization of
sharing. Keep sequence inspection as a slice and debugging as a vector. A
separate module for the new type belongs in the frozen interface inventory.
The `App` field changes at Rust source level (raw producers need `.into()`),
not in Naktam or the serialized proposal format. Preserve `split`, `app`,
`named`, the logical opcode stream and all existing replay entry points.

## Validation gates

Review the [formal obligations](SHARED-SPINES-REVIEW.md) before changing
core. Test physical sharing, two-way isolation including nested writes,
substitution and malformed inputs. Run existing proposal-mutation controls,
cache/relocation/session differentials, application usage-mask and export
checks, formal cross-check, construction and the Mathlib corpus. Measure
allocation traffic and resident peaks separately: atomic clones, extra
allocations on construction, or detachment during traversal can regress
small programs. Do not enable a representation based on clone counts alone.

## Implementation and resource accounting

[Spine](../crates/core/src/term/spine.rs) holds an `Arc<Vec<T>>`. The
argument vector and all of its nested terms stay shared across clones of
`App`. The `Box` containing the head and syntax outside argument vectors
remain owned. The first write copies one vector; writes down a nested
application copy each shared vector on that path, not untouched siblings.
The executable uses the same data structure but is still produced by
traversing and exporting every submitted operand, never by reinterpreting
the draft. The cache codec writes the same per-occurrence tags and operands;
the executable fingerprint invalidates artifacts from older builds.

The baseline is the post-P7, reordered-import release (`e8c5539d…`). P9
(`74a4c1b2…`) changes only elaboration. P10 (`0b497af9…`) additionally shares
application spines. [Raw allocation runs](benchmarks/mathlib-spine-allocations.json)
include full binary and client hashes, phases, per-entry reuse and CPU sets.
These were instrumented on Linux x86-64 with glibc. One fresh process per
workload per build, no persistent artifacts. The table gives **baseline /
P9 / P10** in each column; GB is decimal and MiB is binary.

| Client, process | Allocation calls (millions) | Requested GB | Peak RSS MiB |
|---|---:|---:|---:|
| M31 cold | 66 / 65 / 43 | 2.86 / 2.83 / 1.87 | 82 / 81 / 71 |
| M31 edit session | 100 / 99 / 65 | 4.37 / 4.34 / 2.86 | 143 / 143 / 83 |
| M31 pair | 191 / 180 / 116 | 8.46 / 7.98 / 5.09 | 204 / 204 / 137 |
| M42 cold | 285 / 212 / 117 | 13.11 / 9.60 / 5.21 | 210 / 210 / 189 |
| M42 edit session | 400 / 327 / 184 | 18.52 / 15.01 / 8.33 | 390 / 390 / 221 |
| M42 pair | 369 / 297 / 169 | 16.96 / 13.45 / 7.50 | 390 / 390 / 277 |
| M52 cold | 1,647 / 835 / 424 | 78.73 / 39.80 / 19.63 | 1,049 / 1,048 / 707 |
| M52 edit session | 2,092 / 1,280 / 652 | 99.70 / 60.77 / 30.18 | 1,049 / 1,048 / 708 |
| M52 pair | 2,632 / 1,614 / 751 | 122.49 / 74.44 / 33.98 | 1,049 / 1,048 / 708 |

The four-entry session includes initial check, unchanged check, new local
binder and a same-width literal change. The pairs are RationalAPI/RationalClient,
EqualityAPI/NameClient and PolynomialAPI/PowerAPI. Memory figures are for
the **whole process**, not per entry. Calls count `malloc`, `calloc` and
`realloc` requests observed by the benchmark interposer; `realloc` charges
the full requested size. This is allocation traffic, not bytes simultaneously
live, and excludes allocations outside those APIs. Peak RSS comes from
`getrusage`. Interposition adds work and the runs overlap other builds and
tests, so do not use those wall times for speed comparisons.

To repeat from Mathlib with a release CLI, Python and a C compiler:

```sh
python3 tests/resources.py --naktam "$cli" --allocations --output /tmp/alloc.json
python3 tests/resources.py --naktam "$cli" --output /tmp/times.json
```

Only the first invocation compiles a temporary counter and preloads it into
its benchmark children; it is not a compiler dependency or part of `check`.

## Release timing and validation

[Counter-free comparison](benchmarks/mathlib-spine-time.json), seconds.
Each cell below is **baseline / P9 / P10**. One trial per build and workload,
using `--timings --reduced`, no disk cache or allocation counter. For each
workload the three releases started together with disjoint CPU sets (0–3,
4–7, 8–11), rotating sets between cold, session and pair. All three finished
before starting the next workload. Compiler verification overlapped part
of the run. These are observations, not latency guarantees. Cold and pair
are fresh-process wall times including startup. Warm, new binder and literal
edit are the last three per-entry `elapsed_us` values in a separate four-step
session. All entries matched the allocation runs' input hashes and reuse
counts; the latter did not increase between stages.

| Client | Cold | Warm | New binder | Literal edit | Distinct-client pair |
|---|---:|---:|---:|---:|---:|
| M31 | 3.90 / 3.75 / 2.90 | 0.35 / 0.35 / 0.25 | 1.22 / 1.23 / 0.97 | 0.37 / 0.38 / 0.27 | 11.23 / 10.51 / 7.97 |
| M42 | 14.63 / 10.99 / 7.36 | 0.92 / 0.92 / 0.61 | 4.00 / 4.06 / 3.04 | 0.86 / 0.90 / 0.62 | 18.51 / 15.02 / 10.21 |
| M52 | 77.18 / 41.07 / 27.10 | 2.63 / 2.75 / 1.70 | 13.76 / 14.56 / 9.87 | 3.14 / 3.25 / 1.95 | 116.21 / 73.29 / 45.74 |

P9 benefits cold elaboration most. It did not improve every warm or edit
measurement. P10 reduced allocation traffic and peak memory even in the
edit sessions. It does not share every node, remove full export, change
dependency tracking, or avoid fresh replay when the reserved binder limit
changes. A write to a shared vector can still be expensive.

* `nix develop --offline .#formal -c env RUST_TEST_THREADS=4 make verify`
  passed, including workspace and construction tests, isolated replay,
  frozen surface and definition-access tests, 1,656 Lean definitions and
  theorems audited, 8,203 Rust/Lean cases in agreement, and formatting.
* `production_series` separately matched pre-erasure proposals and executables
  in both M42 import orders. Each switch restored 1,766 elaborations and
  zero kernel admissions.
* Mathlib `tests/check.py --batch --cache --jobs 6` with the P10 CLI and a new
  private cache passed 979 files in default and explicit reduced replay:
  634 positive, 337 rejected and 8 known limitations. All 111 evaluations
  and the 13 original corpus hashes passed. Total 731.494 s under concurrent
  load. No `.nk` or expected-diagnostic changes were needed for P9/P10.
