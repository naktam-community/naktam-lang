# Stable replay across entry binder edits — design

The P11 session benchmarks lose **all** kernel hits on adding a local to
the last body (M31, M42, M52), then recover on editing its literal. The
kernel reserves above all submitted IDs *before* checking the first import.
A change to that reservation is not necessarily a change to any imported
term. Keep that whole scan and the exact pre-erasure checks. Do not edit
submitted terms, ignore proof fields, pad the reserve, change export or
invent a stable source numbering scheme.

## Decision

Use two kinds of identities in the argument for [module replay](MODULE-REPLAY.md):

* Fixed: identities of the immutable bootstrap and of the **exact** submitted
  terms of each matched declaration. This includes zero. Bound the seed by a
  one-time scan of its global types and bodies, not an assumed user cursor.
* Private: replay-generated IDs `reserve + k`, where `k` is positive. Require
  the same number of allocations before the header. Store both cursor endpoints
  as offsets in the history of this invocation. `reserve` is the kernel's
  actual initial cursor after the unchanged full scan. Reconstruct the new
  cursor by checked addition. Only qualified imports may use a changed base.

Only record within `Id::MAX / 2`, including the final cursor. Crossing that
boundary forces a real check. Fail closed rather than wrap the ID allocator.
No translation for differing offsets. Eligibility still requires all P11
read/write versions, exact signature or type and body including every
submitted ID, compatible keys/stores, cold caches, and no escaped scopes.
A version now identifies an environment binding **relative to this run's
reserve**. Never mix absolute and relative hits: even if two absolute
cursors happen to coincide, distinct offsets are a miss.

A signature or ordinary definition only installs exact submitted terms.
The kernel always checks data anew, generating actual fold adapters in the
current supply. Their versions can survive only with equal data inputs,
read sets, earlier versions and relative endpoints. Never copy a generated
body or normalized export out of an old environment. Always check the entry
and export the current environment. Any uncertainty takes the ordinary
replay path. No serialization or authority outside the current seed.

## Validation and measurements

See [formal review](BINDER-REPLAY-REVIEW.md) for the argument and its
limitations. `entry_binder_edits_preserve_replay_of_imports_and_regenerate_fold_ids`
failed on the P11 baseline (zero hits instead of four). It adds and removes
locals and compares all executable fields, including the generated fold.
Standalone kernel tests change submitted binder IDs, forge proofs, change
what a previously valid proof reduces to, and probe bounds and equal absolute
positions reached at different offsets. `tests/check-graphs.py` also compared
72 batch outcomes with cold invocations in each of two modes (default and
reduced with a private disk proposal cache), including 18 rejections each.

Compare the P11 release with this change on Linux x86-64, no disk proposals,
`--batch --timings --reduced`. Use the same [Mathlib workloads](GRAPH-PERFORMANCE.md).
For each client, run the four-entry edit session twice with the two releases
concurrently on disjoint CPU sets 0–3 and 4–7, then swapped. Also measure
one distinct-client pair and one partial-overlap batch per release. These
are local samples, not guarantees or independent single-process cold times.
The [timing trials](benchmarks/mathlib-binder-time.json) include input and
binary hashes, all entry times and phase breakdowns. The compiler test suite
ran concurrently. To reproduce the workloads with saved releases, run from
Mathlib `python3 tests/resources.py --naktam "$bin" --output time.json`.

### Allocations

[Separate instrumented processes](benchmarks/mathlib-binder-allocations.json)
used the Mathlib glibc counter (`--allocations`) under load. Ignore elapsed
times from these runs. Each cell shows **P11 → binder-stable**. These counts
cover the complete session or pair, not just the last edit. Requested bytes
are cumulative; RSS is peak resident memory, not allocation traffic.

| Workload | Allocation calls (millions) | Requested GB | Peak RSS MiB |
|---|---:|---:|---:|
| M31 edits | 65 → 54 | 2.86 → 2.39 | 83 → 83 |
| M42 edits | 184 → 143 | 8.34 → 6.59 | 224 → 221 |
| M52 edits | 652 → 509 | 30.21 → 23.99 | 708 → 708 |
| M31 pair | 91 → 90 | 3.96 → 3.95 | 146 → 145 |
| M42 pair | 169 → 169 | 7.50 → 7.50 | 280 → 280 |
| M52 pair | 712 → 631 | 32.26 → 28.74 | 770 → 769 |

### Elapsed seconds and hits

Mean of two edit sessions, per-entry elapsed time, **P11 → binder-stable**.
The binder edit wraps the last body in a local binding; the literal edit
changes its value from zero to one. All three binder edits previously had
zero kernel hits. These are counts of imported signature and value headers,
not counts of modules. Each recheck includes fresh export.

| Client | Initial | Unchanged | Add binder | Literal edit | Add binder: replay phase only | New kernel hits |
|---|---:|---:|---:|---:|---:|---:|
| M31 RationalAPI | 3.50 → 3.25 | 0.28 → 0.26 | 1.18 → 0.29 | 0.31 → 0.29 | 0.918 → 0.058 | 647 |
| M42 EqualityAPI | 8.32 → 8.19 | 0.60 → 0.67 | 3.25 → 0.68 | 0.66 → 0.67 | 2.656 → 0.044 | 1,755 |
| M52 PolynomialAPI | 26.39 → 26.35 | 1.73 → 1.75 | 10.51 → 1.95 | 1.94 → 1.94 | 8.667 → 0.105 | 2,629 |

The targeted edit was 4.0×, 4.8× and 5.4× faster, respectively. This is
not a general cold speedup. The distinct-client second entries went from
3.21 to 3.18 s (357 hits), 3.25 to 3.67 s (65 hits), and 18.59 to 13.81 s
(2,285 hits). All three previously had zero. More hits need not reduce
wall time, particularly for the reordered M42 clients. When the inserted
module is itself a function that renumbers the original imported terms,
all three still require fresh kernel checks. The partial-overlap case with
only a numeric insertion retains the same 647 / 1,755 / 2,629 hits as P11.

### Correctness runs

* `nix develop --offline .#formal -c env RUST_TEST_THREADS=4 make verify`
  passed, including construction and interchange tests, isolated kernel
  checks, access and surface inventories, 1,762 audited Lean declarations,
  8,203 matching Rust/Lean cases and formatting.
* The optional `production_series` differential checked the API, added
  binder, changed literal, original API, then the other client for each of
  M31/M42/M52. All 15 steps matched a fresh session before erasure and the
  exported executable from a separate kernel without a session.
* Mathlib `tests/check.py --batch --cache --jobs 6` with empty private
  cache and state directories passed all 979 files in both spellings:
  634 accepted, 337 rejected and eight known limitations. All 111 client
  evaluations and 13 original corpus hashes matched. No `.nk` edits.
