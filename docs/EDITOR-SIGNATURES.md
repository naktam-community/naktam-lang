# Linking editor signatures to definitions

At `185b89b`, the [editor scan counts](SHARED-PROGRAMS.md#remaining-editor-work)
reached 54 million span comparisons for M52 in one pass. Both `finish_info`
and `CheckSession::save` searched from the beginning for every signature.
Instrumenting the searches on 128 signed definitions reproduced **65,536
visits for 512 rows** including the checkpoint pass.

## Design and review

Index the signature spans, not the much larger set of hover rows. Use
both endpoints. Process signatures in source order: the last **present**
binding wins, even when it has no definition span. An absent binding
must not overwrite a previous link. Walk the report in order and consume
each key on its **first** match. Keep just the matched row indices in
the prefix saved for the next check until a successful save, then clear the links
in the checkpoint copy. Appended export rows remain in the published
report only. Rebuild the index from the current report on every edit;
never persist indices across edits or use them to restore headers.

The index affects editor metadata only. Review against
[TRUST](../crates/verify/TRUST.md) and [AUDIT](../crates/kernel/AUDIT.md)
found no change to verification rules, replay inputs, cache authority,
formal judgments or construction capabilities.

## Correctness controls

`signature_links_use_first_exact_row_and_last_available_binding` exercises
same-start/different-end rows, duplicate spans and declarations, absent
bindings, a binding without a span, and a shorter checkpoint prefix.
`signature_links_visit_each_row_at_most_once` bounds visits and checks all
128 definition links on both fresh and restored reports. Existing session
controls move imports and cross-file definition targets, compare the entire
analysis with a fresh one, and check a bad edit followed by a repair.

A separate release driver loaded six versions of each M31/M42/M52
client via `DiskProject` and `Bundle::analyze_using` with one session per
client. All 18 complete `Analysis` debug dumps compared byte-for-byte
with `185b89b`, including M52's 111,427 rows on the invalid edit and
111,466 on repair. This checks more than the LSP diagnostics alone.

All 15 entries of the release `production_series` test passed the
[independent differential](MODULE-LINKING.md#validation). Fresh and batch
checks matched for 72 generated entries per replay spelling. Both CLIs
agreed on 21 live source and lock changes per mode, including 10 failures.
`tests/transport.nk` and `naktam-pkgs/main.nk` produced matching outputs.

`tests/check.py --cache --batch --jobs 6` on an isolated
[M74 snapshot](benchmarks/mathlib-index-inputs.json) matched all 1,125
modules in both replay spellings (744 accepted, 373 intended rejections,
eight known limitations), 132 evaluations and all 13 original corpus
hashes. This was a full run on the snapshot, not on later work in progress.

`make verify` passed in the offline formal environment, including the
access inventory, construction and interchange checks, kernel boundary,
audit of 2,047 Lean declarations and 8,203 Rust/Lean comparisons.

## Reproduction

The [editor driver](../crates/xtask/src/bench/editor.rs) needs two release
`naktam-lsp` executables, not the CLI. Each trial starts a fresh server,
opens the same URI, then supplies the contents of each `--edit` file as
an in-memory replacement. It waits for diagnostics for that version
before advancing. It compares the entire diagnostic payload to the first
trial and rejects unexpected successes or failures. For example:

```sh
tmp=$(mktemp -d)
printf 'x : Nat\nx = 0\n' > "$tmp/good.nk"
printf 'x : Nat\nx = True\n' > "$tmp/bad.nk"
cargo xtask editor-speed --before "$before" --after "$after" \
  --source "$tmp/good.nk" --edit "$tmp/bad.nk" --edit "$tmp/good.nk" \
  --invalid 2 --output "$tmp/results.json"
```

For the release comparison use Mathlib `9466c9f` and
`--library Mathlib="$root" --invalid 5 --runs 4`. For each client in
`tests/benchmark.py`'s `ROADMAP`, use its `session_paths` to supply
original, original, Edit0, Edit1, invalid, Edit0. The invalid version is
Edit1 with `probeLocal = 1;` replaced by `probeLocal : Nat = True;`.
The first path is `--source`; the other five are repeated `--edit` flags.

## Release results

[Live language servers](benchmarks/mathlib-index-editor.json), `185b89b` →
indexed. Median milliseconds from notification to versioned diagnostics,
plus median Linux `VmHWM` in MiB sampled before shutdown. Four trials per
binary and client, one server at a time on CPUs 8–11. Ran after compiler
and Mathlib verification, alternating which binary ran first.

| Client | Open | Same text | Add binder | Edit literal | Invalid | Repair | Peak MiB |
|---|---:|---:|---:|---:|---:|---:|---:|
| M31 | 963.2 → 952.7 | 5.0 → 4.6 | 79.8 → 74.4 | 70.4 → 65.5 | 36.8 → 33.4 | 72.1 → 65.1 | 70.2 → 70.2 |
| M42 | 3073.6 → 3074.9 | 13.7 → 14.4 | 211.2 → 173.2 | 195.0 → 151.3 | 126.0 → 105.8 | 189.7 → 144.2 | 159.4 → 159.2 |
| M52 | 8989.2 → 9004.2 | 27.5 → 26.5 | 489.2 → 380.2 | 470.2 → 355.2 | 283.0 → 223.9 | 452.5 → 335.1 | 345.4 → 345.3 |

M52 local edits took 22–25% less time. Its invalid edit and repair saved
59 and 117 ms respectively. M31's two local edits saved about 5 ms each.
Peak memory and opening times were nearly flat, and M42's same-text
median was slightly worse. These are end-to-end timings, not isolated
index costs. In particular, each successful session still copies the
prefix of editor rows into the checkpoint.

### CLI controls

Successful non-editor checks normally have no info rows. In [paired CLI
runs](benchmarks/mathlib-index-time.json) under load, cold times and
short batches varied in both directions. No evidence of a consistent
CLI speedup. In seconds: median wall time of three fresh processes, mean
entry times from two four-entry sessions, then single wall times for the
distinct-client pair and partial-overlap graph. Same [workloads and
profiling settings](SHARED-PROGRAMS.md#release-comparison) as before.

| Client | Cold | Same | Add binder | Edit literal | Pair total | Partial total |
|---|---:|---:|---:|---:|---:|---:|
| M31 | 0.882 → 0.981 | 0.041 → 0.033 | 0.061 → 0.050 | 0.059 → 0.046 | 3.135 → 2.117 | 1.567 → 1.572 |
| M42 | 3.964 → 2.615 | 0.066 → 0.064 | 0.091 → 0.096 | 0.085 → 0.090 | 3.882 → 3.913 | 4.036 → 4.077 |
| M52 | 7.183 → 7.148 | 0.121 → 0.122 | 0.203 → 0.208 | 0.193 → 0.190 | 9.064 → 9.146 | 10.755 → 11.093 |

[Separate allocation runs](benchmarks/mathlib-index-allocations.json)
showed identical allocation counts, one byte more requested per process,
and a maximum peak RSS difference of 420 KiB across all 12 comparisons.
[Proposal and kernel reuse](SHARED-PROGRAMS.md#memory-and-reuse) matched
exactly, including the zero kernel reinstatements after the binder shift.
