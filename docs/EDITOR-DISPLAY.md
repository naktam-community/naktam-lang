# Sharing restored hover text and completion lists

## Reproduction and design

At `2042a02`, [saving rows](EDITOR-ROWS.md) shared the published vector,
but restoring even an exact prefix copied each row's `String` and lists.
The restored-row test failed the display identity assertion. Many rows
show the same type, but using only that text as the key would risk
conflating different completion labels or hole suggestions.

Separate the presentation payload from positions, definition targets and
resolution flags. Share only exact matches of **all** payload fields within
one checker. Clone a handle on restore, still copy and translate every span,
and detach on mutation. Drop the lookup table with its checker. Only rows
kept by callers or the last successful checkpoint retain the shared data.
New hover results and deferred types still come from the current terms.

A second regression counted two link executions for identical editor text
instead of one. The LSP calls `Source::edit` for each version before checking
whether the linked program changed. Avoid the redundant Salsa write for
identical bytes, not the refresh: reload imports, bind symbolic inputs,
check locks, handle errors and publish versioned diagnostics as before.

Review against [TRUST](../crates/verify/TRUST.md) and
[AUDIT](../crates/kernel/AUDIT.md): this is untrusted presentation data
and input change detection. Neither display identity nor text equality can
certify a program. No change to replay, proposal eligibility, kernel rules,
formal judgments, input policy or construction capabilities.

## Implementation and checks

`Info` owns its span, optional definition and resolution flag. The
`InfoDisplay` contains the rendered type, ordered suggestions and ordered
fields. `Displays` uses a hash set with structural equality. Only newly
recorded rows enter the table; restored rows already carry a handle.
Updating a deferred type, or mutating a caller's copy of an individual
row, detaches its display with `Arc::make_mut`. The cost for fresh rows
includes rendering, hashing, and one allocation per distinct payload.
The optimization does not memoize normalization or name resolution.

Rust callers can still read and edit `row.ty`, `row.fields` and
`row.suggestions` via dereferencing. Code constructing or destructuring
`Info` literals must use `display: Arc<InfoDisplay>` instead of those
three inline fields. The debug representation remains flat.

* `restored_rows_share_display_but_not_locations_or_edits` checks identity
  across restoration and between same-type signature rows with different
  targets. Mutating one row must preserve another row, the old report and
  the checkpoint. The display test changes field order and suggestions
  under identical hover text and checks full structural equality.
* `identical_editor_text_preserves_link_but_reloads_dependencies` now counts
  one link for two identical versions, then another after a dependency
  changes. The stdio test updates a closed import on disk without a file
  watcher notification. Identical entry text must still yield versioned
  diagnostics for valid, unchanged, broken and repaired imports.
* All 18 release `Analysis` dumps matched `2042a02` byte-for-byte. All
  18 [partial-overlap and distinct-client reports](EDITOR-ROWS.md#correctness-controls)
  agreed with fresh linking and analysis, with identical reuse counts.
  Generated graphs matched fresh results on 72 entries per spelling.
  Both binaries agreed on 21 live source and lock edits per mode (10
  failures) and the transport and `naktam-pkgs/main.nk` controls.

`make verify` passed in the offline formal shell, including construction,
interchange, the kernel boundary, 2,047 audited Lean declarations and
8,203 Rust/Lean comparisons. All 15 release `production_series` entries
matched independent clean and incremental controls.

The isolated [M78 snapshot](benchmarks/mathlib-hover-inputs.json) passed
`tests/check.py --cache --batch --jobs 6` with private XDG directories.
All 1,145 modules matched in both replay spellings: 760 accepted, 377
expected rejections and eight known limitations. All 136 evaluations
and all 13 original corpus hashes matched.

### Sharing measured directly

A release driver called `DiskProject::load`, `link` and
`Bundle::analyze_using` on each of the [six versions](EDITOR-SIGNATURES.md#reproduction),
even for identical text. Count distinct `Arc::as_ptr` values on the first
report. For later reports, count rows whose display pointer occurs in the
last successful report, keeping that report alive during the comparison.
This is a storage measurement, **not** a lookup or a replay criterion.

| Client | Initial rows | Initial displays | Binder edit: shared / rows | Literal edit: shared / rows |
|---|---:|---:|---:|---:|
| M31 | 19,461 | 3,317 | 19,023 / 19,464 | 19,164 / 19,464 |
| M42 | 53,874 | 8,301 | 52,939 / 53,877 | 53,033 / 53,877 |
| M52 | 111,463 | 15,660 | 110,028 / 111,466 | 110,209 / 111,466 |

## Release results

[Live editor measurements](benchmarks/mathlib-hover-editor.json),
`2042a02` → shared displays and guarded source writes. Same
[six-version protocol](EDITOR-SIGNATURES.md#reproduction), pinned
Mathlib `9466c9f`. Four alternating trials per binary and client after
verification, one server at a time on CPUs 8–11. Median milliseconds to
versioned diagnostics, plus median Linux `VmHWM` in MiB. All versions
and diagnostic payloads matched.

| Client | Open | Same text | Add binder | Edit literal | Invalid | Repair | Peak MiB |
|---|---:|---:|---:|---:|---:|---:|---:|
| M31 | 851.9 → 844.4 | 4.9 → 0.4 | 60.9 → 53.0 | 54.9 → 49.3 | 27.7 → 26.2 | 54.3 → 51.6 | 68.4 → 60.1 |
| M42 | 2621.3 → 2614.6 | 12.3 → 0.9 | 137.6 → 115.7 | 120.4 → 107.4 | 87.9 → 84.9 | 119.0 → 112.0 | 153.7 → 131.8 |
| M52 | 7717.6 → 7676.3 | 29.0 → 1.7 | 309.2 → 275.9 | 304.2 → 260.5 | 193.6 → 191.3 | 289.5 → 259.4 | 317.9 → 270.9 |

Identical-text notifications took 92–94% less time. The version still
changes and the editor still checks imports, but no longer invalidates
the link by rewriting the same bytes. Local edits took 10–16% less time.
On M52 peak memory fell 47 MiB. Open times changed by less than 1%;
this does not address cold checking. This is a paired comparison of the
two changes together, not independent attribution of their costs.

### Editor allocations

[Separate glibc counter runs](benchmarks/mathlib-hover-editor-allocations.json)
used the same six versions once per binary and client. On M52 this
removed 803,666 allocation calls and 172 MB of cumulative requests.
These totals combine display sharing and avoiding the redundant link.

| Client | Allocation calls | Requested bytes | Peak RSS KiB |
|---|---:|---:|---:|
| M31 | 14,374,292 → 14,236,396 | 687,351,768 → 658,593,459 | 70,056 → 61,612 |
| M42 | 42,747,190 → 42,364,682 | 2,018,266,356 → 1,940,396,154 | 157,480 → 134,992 |
| M52 | 123,021,407 → 122,217,741 | 5,709,797,542 → 5,537,657,166 | 325,616 → 277,420 |

### CLI controls

[Paired CLI measurements](benchmarks/mathlib-hover-time.json), seconds.
Median cold process wall time over three runs, then mean entry times
from two short sessions and single-process batch totals for distinct
clients and partial overlap. These checks overlapped compiler tests.
There is no clear throughput change. The disk project already avoided
writing identical source text and successful CLI checks do not build
hover reports.

| Client | Cold | Same | Add binder | Edit literal | Pair total | Partial total |
|---|---:|---:|---:|---:|---:|---:|
| M31 | 0.860 → 0.857 | 0.034 → 0.032 | 0.050 → 0.049 | 0.046 → 0.047 | 2.056 → 1.993 | 1.341 → 1.352 |
| M42 | 2.579 → 2.526 | 0.057 → 0.058 | 0.086 → 0.089 | 0.080 → 0.081 | 3.615 → 3.662 | 3.838 → 3.767 |
| M52 | 6.778 → 6.753 | 0.116 → 0.113 | 0.197 → 0.191 | 0.183 → 0.183 | 8.909 → 8.863 | 10.988 → 10.867 |

[Separate CLI counters](benchmarks/mathlib-hover-allocations.json) showed
identical allocation calls, one extra requested byte per process and a
maximum peak RSS difference of 296 KiB. All [proposal and kernel reuse
counts](SHARED-PROGRAMS.md#memory-and-reuse) matched the previous build.
