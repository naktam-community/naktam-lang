# Sharing editor rows on successful checks

At `e8ed584` the [signature index](EDITOR-SIGNATURES.md) removed repeated
scans, but `CheckSession::save` still cloned the full prefix of `Info`
rows, including owned hover strings and completion lists. The check for
identical first-row addresses in `saved_editor_rows_are_shared_but_caller_changes_are_not`
failed even when no links on that row needed adjustment.

## Design and review

Share the published row vector with one successful checkpoint, not with
the mutable buffer for the next edit. Make mutations detach through
`Arc::make_mut`. Do not clone the rows on save. The report still contains
its final links and export references. Only restore ranges delimited by
header marks, which exclude the export suffix. Move the sorted signature
indices into the checkpoint; clear those targets in each **copied range**
before relocating either endpoint. Recompute them for the current program.
Apply the same operation to both the ordered prefix and individual headers
on graph joins. Never use a translated or new row index to address old data.

This is untrusted metadata. Reviewing [TRUST](../crates/verify/TRUST.md)
and [AUDIT](../crates/kernel/AUDIT.md), no rule or formal judgment needs
to change. No checkpoint is saved before independent replay and successful
export validation. Stale row addresses are not evidence for reuse. Preserve
structural comparisons, diagnostics, checked translation, fallback on
uncertainty and the old checkpoint on failure.

### Implementation limits

`Analysis.info` is now `InfoRows`, a copy-on-write `Arc<Vec<Info>>`.
Rust callers constructing `Analysis` literals with an explicit `info`
field need `rows.into()` instead of `rows`. Indexing, vector methods,
iteration by value or reference, structural equality and debug formatting
are preserved. A mutable borrow of a shared vector can still copy all its
rows. The Naktam language and editor protocol are unchanged.

The cost removed is the **second** copy, on save. The restored range is
still copied into the working report, including its strings. Checkpoint
storage now retains the export suffix even after a caller drops the
report. The suffix is never installed. Configuration rows are still
copied separately. A graph join searches the sorted signature indices
once per restored header, then scans only indices in that header.

## Correctness controls

* Mutate the published report's hover text, span and definition, truncate
  the vector, then restore every header. The result must equal fresh
  analysis. Another test keeps an old report across edits to check that
  later relocation never mutates published results.
* Move the body and make it ill-typed, cut the program at the signature,
  then repair it. The signed name is bound at the new definition even
  on a body error. Only the cut has **no** target. Compare every report
  with fresh analysis. Exercise duplicate spans, an export suffix and
  nonzero source and destination offsets in reversed header order.
* The [release differential](EDITOR-SIGNATURES.md#correctness-controls)
  compared all 18 complete `Analysis` dumps byte-for-byte against
  `e8ed584`, including a failure and repair on each client. The 72-entry
  generated graphs matched fresh checking in both modes; 21 live edits
  per mode matched including 10 failures. Reduced checks of
  `tests/transport.nk` and `naktam-pkgs/main.nk` matched outputs.
* A second release driver checked 18 complete reports for partial-overlap
  and distinct-client batches. For each client use `tests/resources.py`
  `partial_paths` (original, extra value, replacement function), then
  original, second client, original. Compare `Bundle::analyze_using` in
  one project and session against a fresh `DiskProject::single()` and
  `naktam_verify::analyze` on each entry. All reports matched. M52 restored
  2,640 proposals on both insertions, with 2,629 kernel reinstatements for
  the value and none for the function that shifts the binder supply.

The isolated [M75 snapshot](benchmarks/mathlib-rows-inputs.json) passed
`tests/check.py --cache --batch --jobs 6` with private XDG directories:
1,130 modules in both replay spellings (748 accepted, 374 intended
rejections, eight known limitations), 133 evaluations and all 13 original
corpus hashes. This run did not include later work in progress.

All 15 `production_series` release entries matched the clean and
incremental verifier controls. Offline `make verify` passed, including
construction and interchange, the access inventory, the kernel boundary,
2,047 audited Lean declarations and 8,203 Rust/Lean comparisons.

## Release results

[Live editor trials](benchmarks/mathlib-rows-editor.json), `e8ed584` →
shared rows. Same [six-version protocol](EDITOR-SIGNATURES.md#reproduction)
with pinned Mathlib `9466c9f`. Four trials per binary and client, alternating
order, CPUs 8–11, after verification. Median milliseconds to diagnostics
and median Linux `VmHWM` in MiB before shutdown. All diagnostic payloads
and versions matched.

| Client | Open | Same text | Add binder | Edit literal | Invalid | Repair | Peak MiB |
|---|---:|---:|---:|---:|---:|---:|---:|
| M31 | 858.0 → 860.5 | 3.9 → 4.2 | 66.6 → 63.8 | 58.9 → 55.5 | 28.9 → 28.2 | 56.7 → 55.9 | 70.2 → 68.4 |
| M42 | 2719.4 → 2702.4 | 12.0 → 14.0 | 152.4 → 144.5 | 130.5 → 127.8 | 95.1 → 95.7 | 127.0 → 126.4 | 159.2 → 153.7 |
| M52 | 7701.1 → 7738.0 | 23.0 → 29.4 | 330.5 → 308.5 | 306.9 → 304.0 | 195.1 → 191.0 | 291.4 → 287.2 | 345.3 → 318.1 |

The clearest effect is memory: peak usage fell 27.2 MiB on M52. Local
edit medians fell by 0.9–6.7%, but opening times were mixed. Same-text
notifications were slower on all three clients. They can reuse the
published analysis without a new save, so this measurement does not
isolate checkpoint costs. No general latency improvement is claimed.

### Editor allocations

[Separate counter runs](benchmarks/mathlib-rows-editor-allocations.json)
used one six-version session per binary and client with the pinned
Mathlib glibc counter preloaded in the servers only. Requested bytes
are cumulative, not resident memory. On M52 this avoided 494,817
allocation calls and 96.5 MB of requests, including both successful
edits and the failure/repair cycle.

| Client | Allocation calls | Requested bytes | Peak RSS KiB |
|---|---:|---:|---:|
| M31 | 14,462,138 → 14,374,292 | 701,848,036 → 687,348,596 | 72,136 → 70,180 |
| M42 | 42,982,377 → 42,747,349 | 2,059,656,196 → 2,018,268,401 | 162,936 → 157,400 |
| M52 | 123,516,966 → 123,022,149 | 5,806,314,057 → 5,709,835,717 | 353,800 → 325,708 |

### CLI controls

[Paired CLI trials](benchmarks/mathlib-rows-time.json), seconds under
load. Same [control protocol](EDITOR-SIGNATURES.md#cli-controls): cold
median of three processes, means of two short edit sessions, one process
each for distinct clients and partial overlap. No consistent CLI
improvement: M31 edits in particular took longer. The optimization is
for successful editor reports, not for ordinary checking.

| Client | Cold | Same | Add binder | Edit literal | Pair total | Partial total |
|---|---:|---:|---:|---:|---:|---:|
| M31 | 0.859 → 0.902 | 0.054 → 0.052 | 0.073 → 0.083 | 0.074 → 0.079 | 3.459 → 3.422 | 2.211 → 2.220 |
| M42 | 3.408 → 2.858 | 0.060 → 0.062 | 0.091 → 0.094 | 0.085 → 0.085 | 3.804 → 3.734 | 3.900 → 3.948 |
| M52 | 7.079 → 7.102 | 0.119 → 0.121 | 0.204 → 0.207 | 0.192 → 0.194 | 9.337 → 9.319 | 11.143 → 11.249 |

[Separate CLI counters](benchmarks/mathlib-rows-allocations.json) measured
47–53 extra allocations and 1,881–2,121 additional requested bytes per
process. Empty reports now allocate a shared vector handle too. Maximum
peak RSS difference was 512 KiB. [Reuse counts](SHARED-PROGRAMS.md#memory-and-reuse)
were identical for proposals and independent kernel reinstatements.
