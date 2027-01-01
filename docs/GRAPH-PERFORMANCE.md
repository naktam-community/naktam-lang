# Partial import overlap — P8 and P11

The compiler checkout has the earlier P1–P10 changes on top of `21fcb5d`;
Mathlib is based on `03985ad`. Compare three local release builds, **P10 /
P8 / P11**, not three Git revisions. P10 is the completed shared-spine
baseline. P8 adds [dependency-closed elaboration](CHECK-SESSIONS.md#p8-dependency-closed-imports)
with P7 replay. P11 additionally uses [module admission logs](MODULE-REPLAY.md).
See the separate [formal review](MODULE-REPLAY-REVIEW.md) for the scope of
the observation lemmas and Rust trust obligations.

## Reproduction

Build each executable with `nix develop --offline -c cargo build --locked
--release -p naktam-cli`. From the Mathlib checkout run the following for
each saved executable, with `cc` available for the second command:

```sh
python3 tests/resources.py --naktam "$bin" --output time.json
python3 tests/resources.py --naktam "$bin" --output allocations.json --allocations
```

Each workload starts a new process using `--reduced --timings`, no disk
proposals. A cold check is non-batch; the others are batch sessions. Client
pairs are RationalAPI → RationalClient, EqualityAPI → NameClient, and
PolynomialAPI → PowerAPI. A session checks the API twice, adds a local
binder to the last definition, then edits just the literal in that binder.
A partial-overlap batch checks the API, prepends an independent module
exporting `value = 0`, then replaces it with one exporting
`value = (n : Nat) => n`. Both edits shift positions; the second also
shifts binder allocation. Only temporary copies are changed. Success,
ordered results and all file hashes are required. A count of zero means
fresh work, not failure. Data and root code always get fresh kernel checks.

[Timing trials](benchmarks/mathlib-graph-time.json) use one sample per
workload and build on Linux x86-64. As in the P9/P10 measurements, start
the three executables together with disjoint CPU sets 0–3, 4–7 and 8–11,
rotating sets between workloads. Finish all three before the next workload.
[Allocation trials](benchmarks/mathlib-graph-allocations.json) are separate,
with a glibc counter only in benchmark children. Ignore timings in those
trials: they overlap other tests. Memory is whole-process peak RSS, not
retained heap or per-entry allocation. Calls and requested bytes are
cumulative. Full hashes, phase times and counts are in the raw files.

## Results

All tables give **P10 / P8 / P11**. Times below are seconds from the run
**after** verification. A [second set under compiler verification load](benchmarks/mathlib-graph-concurrent.json)
used a different rotation. Do not treat small differences or individual
cold measurements as statistically significant. The time and allocation
runs agree on all input hashes and hit counts.

Cold and pair totals are whole-process wall times. Warm, binder and literal
are per-entry elapsed times within the four-entry edit session.

| Client | Cold | Warm | Add binder | Edit literal | Distinct-client pair |
|---|---:|---:|---:|---:|---:|
| M31 | 2.65 / 2.74 / 2.76 | 0.23 / 0.24 / 0.24 | 0.91 / 0.92 / 0.99 | 0.26 / 0.26 / 0.26 | 7.30 / 5.67 / 5.87 |
| M42 | 7.11 / 7.11 / 7.22 | 0.58 / 0.57 / 0.57 | 2.93 / 2.86 / 3.10 | 0.60 / 0.60 / 0.59 | 10.00 / 10.02 / 10.68 |
| M52 | 25.12 / 25.25 / 25.49 | 1.67 / 1.68 / 1.75 | 9.74 / 9.90 / 10.84 | 1.92 / 1.92 / 1.87 | 45.49 / 44.41 / 46.06 |

The next table isolates the second client of the pair and both modified
clients in the partial-overlap batch. The last column is the **whole**
three-entry partial batch including its initial cold entry.

| Client | Pair: second | Insert value | Replace with function | Partial total |
|---|---:|---:|---:|---:|
| M31 | 4.53 / 2.87 / 3.00 | 2.69 / 0.88 / 0.27 | 2.55 / 0.87 / 0.99 | 8.03 / 4.49 / 4.13 |
| M42 | 2.98 / 2.98 / 3.25 | 6.62 / 2.79 / 0.66 | 6.32 / 2.77 / 3.09 | 19.70 / 12.37 / 10.94 |
| M52 | 19.87 / 18.27 / 18.85 | 24.60 / 9.77 / 1.90 | 22.99 / 9.57 / 11.09 | 73.61 / 45.40 / 40.01 |

Counts are `proposal+kernel`, **not additive**. All first entries were
fresh. The last three columns were identical across stages.

| Client | Pair: second | Insert value | Replace with function | Warm | Add binder | Edit literal |
|---|---:|---:|---:|---:|---:|---:|
| M31 | 360+0 / 650+0 / 650+0 | 0+0 / 650+0 / 650+647 | 0+0 / 650+0 / 650+0 | 662+647 | 661+0 | 661+647 |
| M42 | 1766+0 / 1766+0 / 1766+0 | 0+0 / 1766+0 / 1766+1755 | 0+0 / 1766+0 / 1766+0 | 1776+1755 | 1775+0 | 1775+1755 |
| M52 | 2296+0 / 2476+0 / 2476+0 | 0+0 / 2640+0 / 2640+2629 | 0+0 / 2640+0 / 2640+0 | 2648+2629 | 2647+0 | 2647+2629 |

| Process | Calls (millions) | Requested GB | Peak RSS MiB |
|---|---:|---:|---:|
| M31 cold | 43 / 43 / 43 | 1.87 / 1.87 / 1.87 | 71 / 71 / 71 |
| M31 session | 65 / 65 / 65 | 2.86 / 2.86 / 2.86 | 83 / 83 / 83 |
| M31 pair | 116 / 91 / 91 | 5.09 / 3.96 / 3.96 | 137 / 144 / 146 |
| M31 partial | 128 / 74 / 62 | 5.54 / 3.17 / 2.70 | 97 / 110 / 123 |
| M42 cold | 117 / 117 / 117 | 5.21 / 5.21 / 5.21 | 189 / 189 / 189 |
| M42 session | 184 / 184 / 184 | 8.33 / 8.34 / 8.34 | 221 / 221 / 223 |
| M42 pair | 169 / 169 / 169 | 7.50 / 7.50 / 7.50 | 277 / 277 / 280 |
| M42 partial | 348 / 220 / 178 | 15.59 / 9.71 / 7.96 | 246 / 312 / 333 |
| M52 cold | 424 / 424 / 424 | 19.63 / 19.63 / 19.63 | 708 / 708 / 708 |
| M52 session | 652 / 652 / 652 | 30.18 / 30.20 / 30.21 | 708 / 708 / 708 |
| M52 pair | 751 / 712 / 712 | 33.98 / 32.25 / 32.26 | 708 / 765 / 770 |
| M52 partial | 1270 / 769 / 626 | 58.89 / 35.00 / 28.79 | 804 / 759 / 804 |

### Interpretation and limits

* Inserting an unrelated numeric module previously invalidated every
  proposal and admission. In the measured P11 runs that entry was about
  10×, 10× and 13× faster on M31/M42/M52, respectively. Including cold
  start and the second, binder-shifting edit reduced total partial-batch
  time by 49%, 44% and 46%. The concurrent trial showed the same direction.
* This is not a general cold speedup. Cold checks measured 1–4% slower;
  ordinary warm and literal edits saw little change. Adding a binder to
  the root still required fresh replay, and took 6–11% longer in this run.
  P11 records reads on fresh imported judgments even if a later invocation
  never uses them. There is no reuse across processes except opt-in
  untrusted disk proposals. All submissions still pay preflight and export.
* P8 restored more elaborations for distinct M31 and M52 clients. None of
  these pairs got kernel hits. P11 needs exact terms, cursor and writer
  identities; a differently numbered but alpha-equivalent import is **not**
  a hit. Pair totals improved 20% for M31, but regressed 7% for M42 and 1%
  for M52. P8 without P11 was faster than P11 on all three pairs here.
* Allocation volume for each partial batch roughly halved. This does not
  imply smaller peaks: retaining the last successful proposals and logs
  while rebuilding the current state, including moving binders through
  shared terms, can keep multiple copies live at once. M42 partial RSS
  grew from 246 to 333 MiB, M52 pair RSS from 708 to 770 MiB. A session
  retains only the most recent success; failure cannot evict it.

## Independent checks

* The regression for inserting a sibling failed at zero instead of ten
  proposal hits before P8. On the P8 compiler the standalone kernel test
  failed at zero instead of three rejoined admissions before P11. The
  tests also compare failed replays with a fresh kernel, invalidate an
  unchanged transitive proof, and ensure a bad edit cannot publish.
* `cargo xtask check-graphs --naktam "$bin"` in the compiler repo
  generates 36 clients in a temporary workspace. It changes dependencies,
  import order, offsets, binder counts and proof endpoints, including a
  constructor match. It compares each batch result with fresh diagnostics,
  then walks the same clients in reverse. Both default and reduced with
  private disk proposals matched all 72 results each, including 18
  rejections each. Total default hits across successful entries were
  **107 / 445 / 445** elaborations and **32 / 32 / 124** kernel admissions.
  With disk proposals: **463 / 585 / 585** elaborations, same kernel counts.
* P8 passed the 33 M31/M42/M52 modules in both replay spellings. P11 ran
  the entire Mathlib `tests/check.py --batch --cache --jobs 6` in an empty
  temporary cache: **979** modules in default and explicit reduced replay,
  634 accepted, 337 invalid controls rejected, 8 known limitations reproduced,
  111 evaluations and all 13 corpus hashes matched. Wall time 763.947 s
  under load, not used for speed comparisons. No `.nk` file was modified.
* The release `production_series` differential ran in this order at P8
  and P11, without disk proposals: for each pair in turn, API → numeric
  insertion → binder insertion → other client → API (15 steps, one
  session). All matched a fresh session, including types, bodies before
  erasure, marks, spans, dictionary binders, proofs, cache origins and
  full executables. The P11 differential also submitted every restored
  proposal directly to a new kernel **without** a replay session and
  compared all executable fields. To run on local clients, set
  `CENSUS_LIBRARY` to `Mathlib=DIR` with an absolute directory and `CENSUS_SERIES`
  to colon-separated absolute entry paths, then run
  `cargo test --locked --release -p naktam-verify --lib production_series -- --ignored --nocapture`.
* `nix develop --offline .#formal -c env RUST_TEST_THREADS=4 make verify`
  passed, including workspace, construction and interchange tests, kernel
  isolation, raw-map and frozen surface tests, Lean audit of 1,699 definitions
  and theorems, all 8,203 Rust/Lean comparisons and formatting. The first
  attempt hit OS error 26 when launching a temporary construction worker;
  `interface_workers_keep_loading_errors_in_the_worker` passed alone and
  the full command passed on rerun without changing the fixture.
