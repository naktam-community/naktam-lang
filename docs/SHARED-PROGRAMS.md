# Sharing linked syntax with a checkpoint

Sharing syntax cut repeated local edit time by 9.6–20.7% and reduced
peak RSS in all nine batch workloads. It did not improve cold checks or
consistently speed up the editor.

[Incremental qualification](MODULE-LINKING.md) still assembles a new linked
program with current spans and symbolic input shapes. After successful
checking, `CheckSession::save` deep-copied that entire program, including
all nested expressions, signatures and scope maps, even on a warm hit. The
nonempty pointer-sharing assertion in `checkpoint_shares_linked_syntax_but_not_subsequent_edits`
failed at that boundary. Verification for execution could also copy the
same syntax into `Verified` for inspection.

Keep value semantics for `Program`, but clone one `Arc` to share a complete
snapshot. A mutable borrow must first detach **all** fields with `Arc::make_mut`;
there is no interior mutability. This costs one allocation for a fresh program
and can still cost a full copy for an edit through a shared handle. The normal
linker mutates only a newly constructed program before publication. Rust callers
constructing a literal now use `ProgramData { ... }.into()`; borrow the payload
as `&mut *program` for simultaneous mutable field borrows. Existing checker
entry points and the Naktam language do not change.

## Boundary review

This is ownership of **untrusted input**, not a certificate. Equality is
structural. No pointer, reference count, syntax handle or cache hit grants
permission to reuse a header. Proposal matching, independent replay and the
success-only checkpoint publication point stay unchanged. `Verified`'s
inspection copy is not the source of executable definitions. There is no
change to the [frozen interface](../crates/verify/TRUST.md), [admission
rules](../crates/kernel/AUDIT.md), disk format, or formal judgments.

## Validation

The regression compares the entire checkpoint with a separately linked
program, edits the proof type to require `Pack 8` instead of `Pack 7`,
and requires the same rejection as fresh verification. It then changes
locations, dictionary and type tables, constructors, export references,
keys and a selected store output through another clone. The saved input
must remain intact, and the original program must still verify.

The [module linking differential](MODULE-LINKING.md#validation) matched
27 complete fresh and incremental bundles. Generated graphs matched fresh
checks on 72 entries per mode (including 18 rejections). The previous
release matched the same graphs in default and verbose reduced batches and
all 21 live same-path source and lock mutations in both test modes. Reduced
checks of `tests/transport.nk` and `naktam-pkgs/main.nk` matched outputs.

`tests/check.py --cache --batch --jobs 6` with private XDG directories
passed on the isolated [M73 snapshot](benchmarks/mathlib-share-inputs.json)
(678.088 s under load). All 1,119 modules matched in default and reduced
replay: 739 accepted, 372 intended rejections and eight known limitations.
All 132 evaluations and 13 original corpus hashes matched.

[Two M62 recovery batches](benchmarks/mathlib-share-m62.json) matched
including both invalid-evidence diagnostics (`WrongPoint`, `WrongWitness`)
and 2,936 proposal / 2,914 kernel headers reused after repair. Their wall
times were mixed under load: 39.65 → 46.86 and 46.29 → 40.28 seconds.

All 15 release `production_series` entries matched the [independent clean
and incremental controls](MODULE-LINKING.md#validation). `make verify`
passed in the offline formal shell with four Rust test threads, including
construction and interchange tests, kernel boundary checks, 2,047 audited
Lean declarations and 8,203 Rust/Lean comparisons. The access inventory
initially flagged the test's `edited.constructors.clear()`. It now records
that exact mutation of detached source syntax; no production layout access
or scanner rule changed.

## Release comparison

Before → after: the [incremental linker](MODULE-LINKING.md#release-results)
(`link`, CLI SHA-256 `22903fd84563e5c001193cb3e0ba6ae98ec4d1de92cbde35044a395fd419b209`)
→ `share` (`b0fadb2e3cc17a0c7bad809016f3528b056214f595f352f033d1d120302807e7`).
Same pinned M62 clients (`9466c9f`), `tests/resources.py` workloads,
`--timings --reduced`, no disk proposals. Repeated pairs rotated CPU sets.
`$LINK`, `$SHARE` and `$MATHLIB` replace temporary paths in the data.

### Memory and reuse

[Separate glibc counter runs](benchmarks/mathlib-share-allocations.json),
one process per binary and workload. Requested bytes are cumulative, not
live memory. M52's four-entry session requested about 100 MB less and
peaked 17 MiB lower. Both the distinct-client pair and the partial graph
saved 28 MiB of peak RSS. This more than offsets the linker's added peak
in those two workloads, but **not** on the four-entry session (231.8 MiB
before module qualification). The disjoint nine-project stress case
peaked at 27,316 KiB with each binary.

| Workload | Allocation calls (millions) | Requested GB | Peak RSS MiB |
|---|---:|---:|---:|
| M31 cold | 11.10 → 11.10 | 0.479 → 0.479 | 46.8 → 46.8 |
| M31 session | 12.42 → 12.24 | 0.558 → 0.542 | 58.9 → 51.4 |
| M31 pair | 25.58 → 25.46 | 1.087 → 1.077 | 104.0 → 99.3 |
| M31 partial | 16.76 → 16.62 | 0.711 → 0.698 | 106.6 → 102.4 |
| M42 cold | 33.05 → 33.05 | 1.417 → 1.417 | 85.5 → 85.3 |
| M42 session | 35.46 → 34.92 | 1.580 → 1.533 | 127.6 → 106.2 |
| M42 pair | 50.55 → 50.28 | 2.112 → 2.088 | 196.9 → 183.8 |
| M42 partial | 52.17 → 51.77 | 2.196 → 2.161 | 258.1 → 244.7 |
| M52 cold | 98.40 → 98.40 | 4.159 → 4.159 | 206.9 → 206.6 |
| M52 session | 103.76 → 102.63 | 4.513 → 4.413 | 256.0 → 239.2 |
| M52 pair | 126.74 → 126.18 | 5.351 → 5.303 | 422.4 → 394.3 |
| M52 partial | 150.87 → 150.02 | 6.284 → 6.209 | 583.3 → 555.2 |

Identical proposal / kernel reuse counts across both builds. The last
column deliberately shifts the binder supply: a syntax snapshot does not
make previous kernel identities valid.

| Client | Same | Either edit | Second client | Insert value | Replace with function |
|---|---:|---:|---:|---:|---:|
| M31 | 662/647 | 661/647 | 650/357 | 650/647 | 650/0 |
| M42 | 1,776/1,755 | 1,775/1,755 | 1,766/65 | 1,766/1,755 | 1,766/0 |
| M52 | 2,648/2,629 | 2,647/2,629 | 2,476/2,285 | 2,640/2,629 | 2,640/0 |

### Repeated edits

[Two paired sessions per client](benchmarks/mathlib-share-repeat.json)
after verification. Median entry milliseconds over ten cycles of the
[same edit sequence](MODULE-LINKING.md#repeated-edits). Unchanged checks
took 16–23% less time, and the two local edits took 9.6–20.7% less time.
These are end-to-end measurements, not isolated clone costs.

| Client | Unchanged | Edit 0 | Edit 1 |
|---|---:|---:|---:|
| M31 | 33.9 → 28.4 | 48.2 → 41.9 | 46.4 → 41.7 |
| M42 | 72.1 → 55.4 | 100.9 → 80.0 | 91.7 → 82.1 |
| M52 | 135.4 → 113.6 | 225.3 → 195.1 | 219.2 → 198.1 |

### Cold checks, short sessions and distinct clients

[Serial cold checks](benchmarks/mathlib-share-serial.json) with
`tests/check-speed.py --reduced --runs 3` after verification. Median of
three alternating trials per binary, CPUs 8–11, no profiling. All outputs
matched. All three wall medians were 1–2% slower. One-shot checks have no
session checkpoint to share.

| Client | Wall seconds | CPU seconds |
|---|---:|---:|
| M31 | 0.722 → 0.730 | 0.719 → 0.727 |
| M42 | 2.124 → 2.158 | 2.116 → 2.149 |
| M52 | 6.135 → 6.213 | 6.112 → 6.191 |

[Short paired runs](benchmarks/mathlib-share-time.json), seconds. Cold
is median process wall time over three trials. Warm and edits are mean
entry times from two four-entry sessions. Pair and partial totals each
include startup and shutdown of one process. Some runs overlapped compiler
tests. The local edits were faster, but the M42 partial total regressed
and M31/M52 distinct-client totals were nearly flat.

| Client | Cold | Warm | Add binder | Edit literal | Distinct-client pair |
|---|---:|---:|---:|---:|---:|
| M31 | 0.876 → 0.880 | 0.038 → 0.034 | 0.058 → 0.053 | 0.054 → 0.049 | 2.099 → 2.101 |
| M42 | 2.664 → 2.845 | 0.126 → 0.095 | 0.180 → 0.145 | 0.153 → 0.123 | 5.775 → 5.400 |
| M52 | 7.900 → 7.728 | 0.128 → 0.117 | 0.219 → 0.193 | 0.199 → 0.184 | 8.991 → 9.007 |

| Client | Pair: second | Insert value | Replace with function | Partial total |
|---|---:|---:|---:|---:|
| M31 | 1.165 → 1.165 | 0.083 → 0.072 | 0.375 → 0.365 | 1.409 → 1.375 |
| M42 | 1.559 → 1.615 | 0.290 → 0.250 | 1.880 → 2.025 | 6.062 → 6.670 |
| M52 | 1.913 → 1.875 | 0.341 → 0.298 | 3.348 → 3.342 | 10.603 → 10.614 |

### Editor

[Paired language servers](benchmarks/mathlib-share-editor.json), median
seconds to diagnostics across four pairs. Versions and diagnostic payloads
matched, including the invalid edit and repair. The first two pairs ran
under load and the last two after verification.

| Client | Open | Same text | Add binder | Edit literal | Invalid | Repair |
|---|---:|---:|---:|---:|---:|---:|
| M31 | 1.365 → 1.318 | 0.008 → 0.011 | 0.129 → 0.174 | 0.125 → 0.164 | 0.093 → 0.057 | 0.102 → 0.140 |
| M42 | 4.829 → 4.349 | 0.024 → 0.027 | 0.427 → 0.310 | 0.254 → 0.288 | 0.246 → 0.162 | 0.258 → 0.380 |
| M52 | 15.321 → 14.665 | 0.076 → 0.043 | 1.115 → 0.937 | 0.664 → 1.003 | 0.539 → 0.360 | 0.602 → 0.725 |

No consistent editor speedup. All three literal edits and repairs were
slower in the pooled medians. Looking only at the last two pairs, the M52
literal edit took 441 → 446 ms and repair 436 → 435 ms. Changes under
contention were much larger than these differences.

### Remaining editor work

`Checker::finish_info` and the editor branch of `CheckSession::save`
still search linearly for the first information row at each signature's
name span. On fresh successful analysis the following counts come from
summing the one-based position of the first match (or the row count if
missing) across all signatures **once**, not timing either function.

| Client | Signatures | Info rows | Distinct spans | Span comparisons |
|---|---:|---:|---:|---:|
| M31 | 331 | 19,461 | 19,239 | 2,222,451 |
| M42 | 888 | 53,874 | 53,397 | 20,450,496 |
| M52 | 1,324 | 111,463 | 110,743 | 54,226,078 |

An index could avoid the repeated scans. There are duplicate spans, so
keeping only the **last** matching row would change the existing behavior.
