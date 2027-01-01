# Reuse source queries in `check --batch`

Repeated unchanged checks took 25–41% less time on M31/M42/M52. The
tradeoff is higher peak memory in batches. For [actual edits](#repeated-edits)
the improvement was smaller because linking still runs on the whole graph.

At `1812d67` the editor retains its Salsa inputs but the batch loop creates
a fresh database on each row. Even an identical check pays to parse and
link every import. In a preliminary M42 session the repeated entry spent
15 ms discovering and 18 ms linking out of 108 ms total.

## Design before implementation

Keep a bounded, process-local source database separate from `CheckSession`.
Use one root input and one workspace per window so linking has a single
query key, not a retained program for every distinct client. Rebuild the
reachable path map each time; the old map is only a source of candidate
inputs. Even if the previous root becomes an import it must not alias the
current root slot. Publish membership changes, including path changes with
identical text, to the existing tracked linker. Drop the database at fixed
intervals to bound unreachable Salsa inputs. Keep verification alive across
that reset.

Always resolve the entry, project, libraries and locks, read reachable
files, and bind requirements afresh. Compare full text, not timestamps or
hashes. A failed read, inaccessible package or removed file cannot retain
an old dependency. Source keys and store shapes are symbolic, never the
identity of a concrete provider. Do not use open editor buffers or alter
editor discovery. A linked bundle is **not** a judgment. Run `check_using`
even on a complete link hit, including when disk proposals are enabled.

Reviewed [TRUST](../crates/verify/TRUST.md) and [AUDIT](../crates/kernel/AUDIT.md).
This is a CLI/source database change before elaboration, not a trusted rule,
replay change or change to the frozen term representation. Test exact linked
results against independent databases through edits, path and library
changes, failed reads, invalid evidence, symbolic shapes and recovery.

## Implementation and regression

[DiskProject](../crates/db/src/project/disk.rs) owns the database, workspace
and a single entry slot. Its discovery result borrows the project until
linked or dropped. The CLI still binds the freshly discovered requirements
against the current manifest, then updates the keys and store shapes before
querying the linker. For other CLI commands the project is local to one
load. The editor keeps its existing open-buffer policy.

The first membership experiment added the new entry path to the old map.
In `disk_entry_rebuilds_membership_when_the_old_root_becomes_an_import`,
loading B after A then overwrote B's text with A's disk contents. The final
[discovery walk](../crates/db/src/project.rs) starts from a singleton map,
never reuses the entry slot for dependencies, and publishes only successful
reads. If the resulting path-to-input map is unchanged it needs no write.
A different entry path changes that map even if the text is identical.

An eight-entry window bounded historical inputs but kept large unrelated
parse trees alive. For nine separate directories with `main.nk` importing
`Data.nk` (one definition and 60,000 comment lines), peak RSS rose from
27,380 to 42,344 KiB. **Instead of a fixed window**, if any previous
import is absent or becomes the entry, finish that check and retire the
source database before the next load. This preserves overlap on the
transition itself while bounding inputs to the current and preceding
graphs. The stress test then measured 27,380 KiB; repeating with the
final binaries gave 27,200 KiB for both. This bounds input history, not
the size of an individual graph or allocator retention. The verifier's
own checkpoint is independent of source retirement.

## Checks

The database tests compare complete requirements, libraries and linked
bundles with fresh workspaces. A test-only counter checks that an unchanged
entry actually avoids running the linker. Cases include moved files,
same-width edits, a newly invalid proof, syntax failure, lost exports,
file removal and recovery, library remapping, changed output selection,
changed object kind and a missing binding.

A separate live test used a named pipe for `Main.nk` to interleave file
changes with individual batch rows. It rewrote `Lib.nk` while holding its
mtime fixed, removed and restored it, changed lock shapes, introduced a
malformed lock and repaired a proof. On all 21 rows (ten failures) errors
matched fresh single-row batches; all fields except elapsed time matched
`1812d67`. This held for default and verbose reduced checks with disk
proposals. Using fresh **batch** controls matters: the standalone CLI
renders the causes of a malformed lock on separate lines.

`tests/check-graphs.py` agreed with fresh checking on 72 rows, including
18 failures, in each replay mode. Default and verbose reduced batch rows
also matched the previous binary except for elapsed time. The three
alternating `tests/check-speed.py` trials on `tests/transport.nk` and
`naktam-pkgs/main.nk` returned identical output.

`tests/check.py --cache --batch --jobs 6` passed on an isolated [M67
snapshot](benchmarks/mathlib-sources-inputs.json). Both replay spellings
matched on 1,083 modules: 709 accepted, 366 rejected as expected and eight
known limitations. All 126 evaluations and 13 original corpus hashes
matched. The snapshot includes `RingArithmetic`, missing in an earlier
incomplete selection of files that stopped at a missing-import error.
The live Mathlib checkout was not edited.

`nix develop --offline .#formal -c env RUST_TEST_THREADS=4 make verify`
passed: workspace tests, construction and interchange workflows, isolated
kernel checks, Lean audit of 2,047 definitions and theorems, 8,203 Rust/Lean
comparisons and formatting. The separate release `production_series` test
passed on 15 entries (M31/M42/M52 original, binder, literal, restore and
second client). This compares clean elaboration without reduction reuse
and with copying substitution, incremental checking and execution, and
fresh call-local kernel replay. It uses fresh project loaders; the live
and database comparisons above cover reuse before the verifier.

## Release results

Before → after, `free` (`1812d67`) → `sources`. Same pinned M62 inputs
(`9466c9f`), no disk proposals. The paired command-line checks use
`tests/resources.py` with `--timings --reduced`, swapping disjoint CPU
sets between trials. The machine was shared with other verification jobs.
The serial checks and repeated edit cycles ran after compiler verification.
Temporary paths in raw samples use `$FREE`, `$SOURCES` and `$MATHLIB`.

### Repeated edits

[Two paired sessions](benchmarks/mathlib-sources-repeat.json) per client.
Start with the original file, repeat it unchanged, add a local binder and
change its literal. Then repeat the last file unchanged and switch between
the two edited versions four more times. Each column is a median of ten
entry times in **milliseconds**. The last two steps of subsequent cycles
are same-width edits, not additional binder insertions. D+L is the sum of
discovery and link time within each entry.

| Client | Unchanged | Edit 0 | Edit 1 | D+L unchanged | D+L edit 0 | D+L edit 1 |
|---|---:|---:|---:|---:|---:|---:|
| M31 | 46.6 → 34.8 | 55.2 → 53.9 | 53.9 → 51.5 | 11.65 → 0.19 | 11.86 → 10.39 | 11.65 → 8.94 |
| M42 | 115.5 → 74.7 | 121.0 → 117.7 | 119.1 → 114.6 | 41.72 → 0.77 | 41.65 → 32.35 | 41.44 → 31.95 |
| M52 | 247.7 → 146.7 | 295.7 → 271.4 | 286.5 → 276.4 | 92.56 → 1.57 | 93.27 → 69.60 | 91.72 → 71.44 |

On unchanged M52, discovery and linking together fell by 91 ms. The
remaining 147 ms still includes verification and independent replay.
On edits the medians fell by 2.5–8.2% across these clients; in particular
M52 still spends about 70 ms on discovery and linking. Different entry
paths must not reuse the old bundle just because the imports agree.

### Short sessions and distinct clients

[Paired CLI samples](benchmarks/mathlib-sources-time.json) in seconds.
Cold is median process wall time over three trials. Warm and local edit
columns are mean entry times from two four-entry sessions. Pair and partial
totals each measure a single process, including shutdown. Per-entry times
do not charge the final database drop to the last row.

| Client | Cold | Unchanged | Add binder | Edit literal | Distinct-client pair |
|---|---:|---:|---:|---:|---:|
| M31 | 0.828 → 0.820 | 0.052 → 0.038 | 0.065 → 0.062 | 0.060 → 0.056 | 2.068 → 2.064 |
| M42 | 2.447 → 2.487 | 0.119 → 0.076 | 0.136 → 0.128 | 0.122 → 0.105 | 3.806 → 3.727 |
| M52 | 7.000 → 7.096 | 0.233 → 0.135 | 0.313 → 0.274 | 0.285 → 0.248 | 12.291 → 10.000 |

| Client | Pair: second | Insert value | Replace with function | Partial total |
|---|---:|---:|---:|---:|
| M31 | 1.142 → 1.134 | 0.086 → 0.081 | 0.359 → 0.363 | 1.332 → 1.340 |
| M42 | 1.256 → 1.212 | 0.212 → 0.197 | 1.262 → 1.238 | 4.067 → 4.098 |
| M52 | 2.539 → 2.248 | 0.420 → 0.396 | 3.448 → 3.547 | 12.914 → 11.859 |

The second distinct client improved in these trials, but partial totals
went in both directions. Much of the M52 pair difference arose on the
first entry, before any reuse. These single trials do not establish a
general batch throughput gain.

[Serial cold checks](benchmarks/mathlib-sources-serial.json), median of
three alternating `tests/check-speed.py --reduced --runs 3` trials with
CPUs 8–11, no timing instrumentation. The single-entry path has no previous
source graph to reuse. Outputs matched on every trial.

| Client | Wall seconds | CPU seconds |
|---|---:|---:|
| M31 | 0.774 → 0.735 | 0.770 → 0.732 |
| M42 | 2.152 → 2.134 | 2.144 → 2.125 |
| M52 | 6.323 → 6.321 | 6.298 → 6.294 |

### Reuse, memory and recovery

All input hashes, header counts, proposal counts and kernel reinstatement
counts matched across the timing and counter builds for the same workloads.
[Reuse counts](OCCURRENCE-QUERIES.md#reuse-and-memory) are unchanged. For
example M52 reinstates 2,629 kernel headers unchanged and on either local
edit, 2,285 for the next client and zero when the additional import shifts
submitted binders. Source reuse cannot override this invalidation.

[Separate glibc allocation measurements](benchmarks/mathlib-sources-allocations.json),
one process per workload per binary. Batches requested fewer cumulative
bytes but retained more memory at peak. M52's four-step session saved
about 207 MB of allocation requests at the cost of 16 MiB more peak RSS;
the distinct pair's peak rose by 31 MiB. No memory saving is claimed.

| Workload | Allocation calls (millions) | Requested GB | Peak RSS MiB |
|---|---:|---:|---:|
| M31 cold | 11.14 → 11.14 | 0.482 → 0.482 | 46.2 → 46.2 |
| M31 session | 12.70 → 12.50 | 0.597 → 0.568 | 48.1 → 53.2 |
| M31 pair | 25.64 → 25.61 | 1.098 → 1.092 | 91.6 → 96.1 |
| M31 partial | 16.90 → 16.84 | 0.733 → 0.721 | 96.3 → 101.2 |
| M42 cold | 33.14 → 33.14 | 1.424 → 1.424 | 85.1 → 85.5 |
| M42 session | 36.32 → 35.67 | 1.699 → 1.601 | 101.5 → 115.3 |
| M42 pair | 50.77 → 50.65 | 2.145 → 2.121 | 171.0 → 184.9 |
| M42 partial | 52.63 → 52.39 | 2.265 → 2.218 | 231.7 → 245.6 |
| M52 cold | 98.59 → 98.59 | 4.176 → 4.176 | 206.6 → 206.7 |
| M52 session | 105.60 → 104.22 | 4.761 → 4.554 | 215.6 → 231.8 |
| M52 pair | 127.16 → 126.92 | 5.415 → 5.368 | 366.5 → 397.9 |
| M52 partial | 151.86 → 151.32 | 6.428 → 6.325 | 530.3 → 558.8 |

[Two M62 batches](benchmarks/mathlib-sources-m62.json) took 100.18 →
104.55 s and 78.85 → 76.98 s under heavy contention. `WrongPoint` and
`WrongWitness` failed identically. `LocalQuotientAPI` recovery retained
2,936 proposals and 2,914 kernel headers. `OuterAPI` and `RatioAPI` each
reused 2,926 proposals, with 1,850 and 1,826 kernel headers respectively.

### Editor control

The editor already used a persistent workspace. [Two paired runs](benchmarks/mathlib-sources-editor.json)
with swapped CPU assignments returned identical diagnostics and versions.
These are mean elapsed seconds with other jobs active, **not** evidence
of an editor speedup.

| Client | Open | Same text | Add binder | Edit literal | Invalid | Repair |
|---|---:|---:|---:|---:|---:|---:|
| M31 | 2.916 → 3.190 | 0.059 → 0.042 | 0.345 → 0.473 | 0.449 → 0.259 | 0.303 → 0.199 | 0.256 → 0.302 |
| M42 | 8.399 → 8.310 | 0.076 → 0.108 | 0.549 → 0.609 | 0.716 → 0.569 | 0.443 → 0.496 | 0.741 → 0.507 |
| M52 | 23.037 → 23.478 | 0.162 → 0.167 | 1.546 → 1.601 | 1.785 → 1.014 | 1.018 → 1.027 | 1.721 → 1.684 |
