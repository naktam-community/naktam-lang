# Check without building runtime code

## Design

In the [sparse baseline](SPARSE-SUBSTITUTION.md) the M52 exact repeat spends
about 1.17 s of 1.57 s in export **after** independent replay. Nothing in
`check` (single, batch or cached) or editor analysis consumes `Executable`.
The expensive part includes normalizing every ordered definition type for
runtime layout information. This is separate from checking those types.

Keep a single replay and a single session transaction. Select one of two
private kernel finishers after replay. `recheck` still materializes exactly
the same `Executable`. New `validate` returns only `Result<()>`, never an
execution capability or a partial `Verified`. Only publish histories and
compiler checkpoints on success, including when switching finishers. Keep
bootstrap, sealing, signature checking, symbolic entry checks, proof terms,
data regeneration, evidence and conversion unchanged. Cache proposals
cannot supply either a validation bit or a kernel checkpoint.

The only fallible runtime conversion today is rejection of a remaining
`Meta`, `Certificate` or `Case` anywhere, even inside erased arguments.
Check a **sufficient** condition on the admitted environment: no such node
in any definition, global type, entry, entry type or normalization cache;
no local substitutions; all ordered types present. Normalization by the
kernel's closed computation rules preserves absence of these nodes. Thus
neither the exported definitions nor normalized types can fail conversion.
On doubt, run the original full export and discard its result. In particular,
never reject merely because the raw environment failed the scan: some
bindings are not exported and reduction can discard syntax. Never inspect a
proposal in place of the admitted state. This argument concerns returned
diagnostics, not resource exhaustion or totality of arbitrary bootstrap seeds.

Model the residual check, including erased inputs, and closure under the
structural operations of normalization in Lean. Review separately before
implementation. Exercise corrupt proposals, hidden residuals, reduction and
unused bindings, session publication and mixed use, full vs validation-only
edits and cold vs warm diagnostics. Measure release time, allocations, RSS
and independent reuse; retain a timed export phase even for unit results.

## Implementation and checks

See the [pre-implementation review](CHECK-EXPORT-REVIEW.md),
[Lean model](../formal/Naktam/CheckExport.lean) and
[kernel finishers](../crates/kernel/src/lib.rs). The optional `test-support`
build marks full materialization inside `export`; the ordinary CLI does not
include that probe. `editor_replays_but_only_execution_materializes` failed
on the old implementation with the probe and passes after the change.
The kernel tests inject residuals into low-level seeds, including an erased
transport operand, a list in an annotation and a normalized-away type.
The verifier's `reject_program` mutations now require identical diagnostics
from full and validation-only replay.

- The verifier selects typed `()` or `Executable` results. Its single path
  performs elaboration, constructs the submission, checks it and commits on
  success. `CheckSession` can alternate validation and execution; it stores
  no code. A failed export cannot publish even a successful header trial.
- `Bundle::check_using` borrows the linked program instead of cloning it for
  `Verified`; it returns the checked header count. The CLI shares loading,
  input binding, origin-aware diagnostics, artifact-key remapping and frozen
  snapshot checks with full verification. Verification for evaluation,
  lowering, construction, publication and workspace synchronization still
  requests the complete executable. The editor retains its separate analysis
  metadata and exact-program short circuit.
- `tests/check-graphs.py` matched fresh diagnostics on 72 ordered clients
  (18 failures) per mode, including cache-backed reduced replay. A separate
  comparison of these batches against the prior full-export release gave
  identical errors, statuses, header and reuse counts in default and verbose
  reduced checks. The optional `production_series` differential also compares
  a validation-only session's **pre-erasure** checkpoint to fresh full
  verification with copying substitution; it compares both reuse counts
  to incremental full verification. No Mathlib dependency is required by
  `make verify`.

On 2026-12-31 `nix develop --offline .#formal -c env RUST_TEST_THREADS=4
make verify` passed, including the boundary, offline construction and
interchange tests, the audit of 1,880 Lean declarations and agreement on
8,203 Rust/Lean cases. The 15-input release `production_series` passed
(API, two edits, restore, second client for each workload). Mathlib
`tests/check.py --naktam "$bin" --cache --batch --jobs 6` with isolated
cache and state directories passed: 979 modules in **both** spellings, 634
accepted, 337 negative controls, 8 known limitations, 111 evaluations,
and the 13 original hashes unchanged.

## Measurement method

Compare the preceding sparse-substitution release with the validation-only
change, both local builds over `21fcb5d`, Mathlib over `03985ad`. Use
`nix develop --offline -c cargo build --release --locked -p naktam-cli`
for each version. Run Mathlib's `tests/resources.py` workloads as in the
[graph benchmarks](GRAPH-PERFORMANCE.md#reproduction), without persistent
artifacts. Run the two versions concurrently on disjoint Linux CPU sets
0–3 and 4–7, swapping assignments between repetitions. Other verification
jobs shared the machine. Cold and distinct-client pair times include process
startup and exit. Warm and edit timings are individual batch entries. Cold
is the median of three processes; session entries are means across two
four-step processes. Pairs and partial batches are single observations;
small differences are noisy. Use the separate glibc allocation runs for
cumulative requested bytes and whole-process peak RSS, **not** for timings.

## CLI results

[Raw timings](benchmarks/mathlib-validate-time.json), seconds before → after.
All input hashes and header/reuse counts matched across builds and between
allocation and timing runs.

| Client | Cold | Unchanged | Add binder | Edit literal | Distinct-client pair |
|---|---:|---:|---:|---:|---:|
| M31 | 2.741 → 2.589 | 0.223 → 0.078 | 0.242 → 0.110 | 0.237 → 0.107 | 5.496 → 5.091 |
| M42 | 6.190 → 5.752 | 0.513 → 0.120 | 0.530 → 0.145 | 0.517 → 0.140 | 9.191 → 8.352 |
| M52 | 19.584 → 18.189 | 1.517 → 0.262 | 1.672 → 0.445 | 1.651 → 0.425 | 29.125 → 26.334 |

Mean unchanged `export` fell from 134 to 4 ms, 351 to 10 ms and 1,129 to
23 ms respectively. The M52 unchanged check is 5.79× faster, **not** due
to extra kernel reuse: replay still takes 91 ms (89 ms before). Cold M52
improved only 7.1%; median elaboration and replay remain 11.84 s and 6.11 s.
No comparable speedup is expected when an executable is actually requested.

| Client | Pair: second | Insert value | Replace with function | Partial total |
|---|---:|---:|---:|---:|
| M31 | 2.735 → 2.508 | 0.257 → 0.116 | 0.839 → 0.723 | 3.818 → 3.408 |
| M42 | 2.696 → 2.310 | 0.616 → 0.209 | 2.626 → 2.286 | 9.684 → 8.483 |
| M52 | 9.636 → 8.327 | 1.673 → 0.440 | 7.983 → 6.855 | 28.964 → 25.198 |

The partial process includes its first cold entry. In the next table, counts
are proposal / kernel headers, not additive. Replacing the independent value
with a function shifts submitted binder IDs. Even though the elaborator can
relocate these imports, replay still requires exact submitted terms and
checks them afresh.

| Client | Unchanged | Either local edit | Pair: second | Insert value | Replace with function |
|---|---:|---:|---:|---:|---:|
| M31 | 662 / 647 | 661 / 647 | 650 / 357 | 650 / 647 | 650 / 0 |
| M42 | 1776 / 1755 | 1775 / 1755 | 1766 / 65 | 1766 / 1755 | 1766 / 0 |
| M52 | 2648 / 2629 | 2647 / 2629 | 2476 / 2285 | 2640 / 2629 | 2640 / 0 |

## Live editor results

[Raw editor trials](benchmarks/mathlib-validate-editor.json) use two pairs
of fresh `naktam-lsp` release servers per client with CPU assignments
swapped. Initialize over stdio with `initializationOptions.libraries.Mathlib`
set to the absolute Mathlib root. Open the API at its file URI. Send
full-text `didChange` notifications with increasing versions: same text,
then both `tests/benchmark.py:session_paths` edits, then replace
`probeLocal = 1;` with `probeLocal : Nat = True;`, then restore the first
edit. Measure from sending each notification through receiving matching
`publishDiagnostics`. Require the same URI, version and complete diagnostics
on both releases, nonempty only for the invalid edit. Means in seconds,
before → after, under concurrent load (including the Mathlib suite for the
first pair); compare within pairs, not to the separate CLI trials.

| Client | Open | Same text | Add binder | Edit literal | Invalid | Repair |
|---|---:|---:|---:|---:|---:|---:|
| M31 | 4.243 → 3.661 | 0.011 → 0.014 | 0.352 → 0.162 | 0.300 → 0.148 | 0.064 → 0.064 | 0.298 → 0.147 |
| M42 | 11.517 → 10.624 | 0.027 → 0.045 | 1.020 → 0.429 | 0.956 → 0.373 | 0.292 → 0.295 | 0.988 → 0.375 |
| M52 | 38.694 → 34.797 | 0.066 → 0.084 | 3.276 → 1.367 | 3.070 → 1.224 | 0.828 → 0.772 | 3.349 → 1.088 |

Successful edits benefit. Identical text was slightly slower in these trials;
it already reuses the previous analysis without entering the checker. The
invalid edit fails during elaboration and does not reach either finisher.
There is no reason to expect a gain on either path. Time to open a large
file is still dominated by cold checking, not export.

## Allocation results

[Raw allocation trials](benchmarks/mathlib-validate-allocations.json), one
process per release and workload. RSS is not retained heap; a session includes
its cold first entry. The CLI also avoids cloning the linked program for
`Verified`, so these are end-to-end effects, not just the residual scan.

| Process | Allocation calls (millions) | Requested GB | Peak RSS MiB |
|---|---:|---:|---:|
| M31 cold | 31 → 29 | 1.36 → 1.27 | 71 → 46 |
| M31 session | 39 → 32 | 1.81 → 1.45 | 83 → 48 |
| M31 pair | 64 → 59 | 2.83 → 2.60 | 145 → 93 |
| M31 partial | 44 → 38 | 1.97 → 1.70 | 123 → 96 |
| M42 cold | 85 → 79 | 3.82 → 3.52 | 189 → 88 |
| M42 session | 107 → 83 | 5.01 → 3.82 | 221 → 101 |
| M42 pair | 120 → 108 | 5.40 → 4.81 | 279 → 172 |
| M42 partial | 128 → 110 | 5.80 → 4.91 | 332 → 231 |
| M52 cold | 258 → 239 | 12.00 → 11.07 | 482 → 225 |
| M52 session | 326 → 249 | 15.58 → 11.85 | 549 → 226 |
| M52 pair | 369 → 328 | 17.05 → 15.06 | 768 → 371 |
| M52 partial | 390 → 332 | 18.16 → 15.36 | 803 → 517 |
