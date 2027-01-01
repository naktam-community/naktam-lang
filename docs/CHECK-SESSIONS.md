# Check sessions and profiling

For P8/P11 results against the shared-spine release, see
[partial-overlap benchmarks](GRAPH-PERFORMANCE.md). The subsequent
[binder-stable replay](BINDER-REPLAY.md) handles entry edits that move
the initial kernel reservation without renumbering imported terms.
See [sparse substitution](SPARSE-SUBSTITUTION.md) for subsequent cold
normalization measurements and [export validation](CHECK-EXPORT.md)
for the follow-up reducing warm check and editor latency. For the next
cold-check comparison, see [repeated reduction demands](REDUCTION-REUSE.md),
[declaration-scoped reuse](DECLARATION-DEMANDS.md)
and [argument occurrence summaries](SPINE-SUPPORT.md).

## What is measured?

`naktam check --timings FILE` prints one JSON line on stderr before any ordinary
diagnostic. Normal checks are silent on success. `version: 1` reports wall
microseconds. `total_us` measures entry loading through verification, not
process startup or JSON formatting. `phases_us` contains only reached phases:
entry resolution, discovery/binding, linking, prelude setup, elaboration,
submission, kernel replay and `export`. On `check` the last phase validates
exportability, not normally building code. Older benchmark tables include
full executable export. First use of the thread's
prelude can occur in linking; it is charged to the enclosing phase. Bootstrap
headers are excluded. `headers` records phase, linked name, kind and time for
each attempted user or imported header. A signature and a body are separate.
Header times overlap the containing phase, parallel siblings can overlap one
another, and speculative attempts followed by a serial retry both appear. Do
not add these numbers together. Profiling does not enable kernel test hooks.

## Reuse and trust

`naktam check --batch [--reduced] [--library NAME=DIR] FILE ...` checks
entries in order. Options precede all files. The CLI emits one JSON line on
stdout per file (`file`, `error`, `elapsed_us`, `headers`, `reused`,
`kernel_reused`). Counts
are null on failure. `--timings` adds one profile on stderr per entry. A bad
entry does not stop later checks; any failure gives a nonzero exit. This is
for offline source projects, not a substitute for `package check`, explicit
input manifests or frozen source validation.

Each entry resolves its project, symbolic inputs and source graph afresh.
The CLI [retains source queries](BATCH-SOURCES.md) within a batch. Files
are still read on every entry. The database keeps one root slot and
resets before the next entry if an imported source leaves the graph.
When edits invalidate the whole link, the compiler and editor can still
[reuse lexical qualification](MODULE-LINKING.md) of imports with unchanged
syntax and scope. Neither kind of reuse supplies a verification result.
`naktam_verify::CheckSession` retains **one** successful linked program and
its elaboration proposal. The [linked syntax snapshot](SHARED-PROGRAMS.md)
is shared with the database until mutation. Input keys and store shapes
must agree. The checker prefers
header-prefix restoration for ordinary edits, including inside the entry.
The restored cut includes only the literal caches available at that cut.
Explanations use a clean run. No pending goals, unifier solutions or
executable are retained.

### P8: dependency-closed imports

The [graph planner](../crates/verify/src/session/graph.rs) works in both
compiler and editor sessions. It compares complete runs of linked declarations
per namespace, including patterns, local candidates, constructor lists,
dictionary visibility and every source location under a single translation
per module. Its conservative edges are lexical: the **whole owner** of every
resolved use and every visible dictionary must have been earlier in both
orders and itself reusable, or absent in both, or the current module. Thus
a change to a formerly missing candidate, a generated family member or a
body hidden behind an alias invalidates downstream readers. It need not
predict which particular term will unfold or which candidate search will
choose. Private/split namespaces, constructors outside the owner, special
implicit compiler lookups and previously warmed imported literal caches use
the ordered path instead. A new error or warmed cache stops further joins.

In the new traversal order, check intervening gaps, replaying any eligible
**untrusted proposals** under their original ordered disk keys. Reinstall
clean signatures and definitions separately, regenerate the candidate index
and copy complete family effects. Move each header's allocation interval,
including uses of earlier IDs. An unmapped ID, uncertain generated spelling
or failed editor translation discards the tentative pass. Check the entry
afresh on a graph join. Export references and [signature links](EDITOR-SIGNATURES.md)
are recomputed. [Editor rows](EDITOR-ROWS.md) share storage at save.
Restoration shares [display text and completions](EDITOR-DISPLAY.md),
but relocates each row and its definition target independently. Rows
follow their own files, and cross-file targets follow their declarations
or dictionary binders. Configuration rows in a moved module fall back.
The language server owns one session per open document, discarded on
remapping; speculative completions use fresh buffers. The experimental
per-header read probes in [DEMAND.md](DEMAND.md) remain test-only.

The [P11 kernel](MODULE-REPLAY.md) separately tracks actual dependency reads
of its own judgments, never treating these frontend edges as authority.

Every submission visits all headers in order from the prelude; the kernel may
reinstate independently replayed, identical imports within the same session.
The checkpoint changes only after replay and export checks both succeed.
`naktam_verify::check_using` borrows the program and returns `()` on success;
`verify` and `CheckSession::verify` still produce a complete `Verified`. Tests include
corrupting a cached proof, editing imported locations, failed edits, deletions,
changes in symbolic inputs and comparison with clean diagnostics. No new
logical, evidence, erasure or conversion rule is used for session reuse.

## Local measurements, 2026-12-30

Source baseline `21fcb5d` and Mathlib `03985ad`, Linux x86-64, release profile.
[Baseline](benchmarks/mathlib-baseline.json): medians of three fresh processes
per client, CPUs 0–3, fixed M31/M42/M52 order. [Phase samples](benchmarks/mathlib-phases.json):
one extra instrumented pass per client on CPUs 4,5,10,11. [Session samples](benchmarks/mathlib-session.json):
one batch of three successful entries per client, CPUs 0–3, before the
M23 elaborator fix. The edit wraps only the last definition body in a local
block. Session times are per entry **inside** the process. Concurrent builds
and other measurements were running; compare cold and warm within each batch,
not small differences across executables. These are not timing assertions.

| Client | Baseline s | Session cold s | Unchanged s | Edited s | Reused after edit | Replayed each time |
|---|---:|---:|---:|---:|---:|---:|
| M31 RationalAPI | 4.93 | 4.91 | 1.08 | 1.15 | 661 | 662 |
| M42 EqualityAPI | 25.58 | 24.13 | 3.75 | 3.83 | 1,775 | 1,776 |
| M52 PolynomialAPI | 193.96 | 197.97 | 15.94 | 19.60 | 2,647 | 2,648 |

M52's separate instrumented run spent 188.23 s in elaboration, 11.68 s in
replay and 2.26 s exporting. The slowest individual definition was
`Mathlib.Analysis.DerivativeProduct.product` at 9.79 s of elaboration. A
warm batch is not a faster cold check and unrelated clients may share little.

```sh
# From naktam-lang with Cargo and Python available:
cargo build --locked --release -p naktam-cli
cli=$PWD/target/release/naktam
cd ../naktam-mathlib
python3 tests/benchmark.py --naktam "$cli" --roadmap --runs 3 --output /tmp/cold.json
python3 tests/benchmark.py --naktam "$cli" --roadmap --session --runs 1 --output /tmp/session.json
"$cli" check --timings --library Mathlib="$PWD" tests/research/m52/PolynomialAPI.nk 2>/tmp/profile.json
python3 tests/check.py --batch --naktam "$cli" --select m23
```

The benchmark runner rotates cold trial order. The correctness runner checks
both spellings separately and additionally verifies diagnostics, evaluations
and the compatibility corpus. It never treats a rejection as a timing sample.

## Subsequent stages

The measurements above predate the [ordered replay log](REPLAY-SESSIONS.md).
`kernel_reused` in successful batch results counts previously admitted
headers reinstated in this process; `reused` counts elaboration reuse,
including compiled proposals. For `--timings`, `artifact` marks an elaborator
header loaded from disk and `replay-reuse` an exact in-memory admission.
`artifact-read` is a subset of elaboration; `artifact-write` is after export.
The `replay` phase includes checking eligibility and freshly checking all
other headers. Never add subphase and enclosing times.
The session benchmark now also edits the new local's literal without changing
its width. At P7–P11, changing the highest binder ID required fresh kernel
replay even for unchanged imports. Today the relative allocation check can
preserve those hits if the imports themselves retain their exact IDs.

### On-demand elaboration and shared closures

In the original M23 `scaledOffset` rejection, the inferred type was already
the expected type. Comparing only against a *partially simplified* goal
caused different amounts of bounded unfolding on each side. Both the
application and outer judgment now recognize the original type. The
standalone `identical_named_result_does_not_demand_the_computation_twice`
regression uses a higher-order fold and includes an invalid goal. The M18
client showed a different problem: inferring `Dec ?p` from a concrete
decision discarded the original proposition in favor of a simplified
equation. `infer_the_original_predicate_of_a_decision` checks that a rigid
family application preserves the typed proposition during inference.

[Goal](../crates/verify/src/infer/demand.rs) delays simplification of eligible
named application goals with no remaining unsolved parameters. It forces a goal at most once if inference
or compatibility needs it. When later arguments solve earlier parameters,
direct product and application comparisons substitute known solutions before
trying closure congruence. This is not an assignment or a cache: the next
comparison sees the current solutions. Any remaining unknowns, certificates
or pattern cases preclude this probe. Evidence, implicit introduction, construction
primitives and unsupported shapes retain their existing paths. The
[closure machine](../crates/verify/src/infer/demand/closures.rs) borrows
immutable term trees and shares environment tails by arena index. A beta
argument carries its defining scope, not the caller's newest binder. Repeated
uses can share a forced head; only un-applied results are memoized. Paired
rigids are distinct from all free source IDs. Product domains are compared
before entering their binder scope. The head-only probe can follow named
aliases. P9 extends positive comparison from alpha/beta congruence to
selective unfolding when two heads differ. Work or depth exhaustion, unknowns, or a
failed comparison defer to ordinary inference and conversion. The probes
cannot supply evidence, change kernel fuel or omit argument checking. Arena
data is discarded after each question; submitted core is syntax with
[immutable shared argument sequences](SHARED-SPINES.md), never closures.

An [exploratory P4/P6 comparison](benchmarks/mathlib-conversion.json) under
variable concurrent load found M52 elaboration at 247.5 s and 158.0 s, but
M31 wall time at 9.55 s and 13.36 s, respectively. One pair per client, not
a speed guarantee. This intermediate P6 build predates the M18 repair and
restricting congruence probes to direct applications and lambdas. That
restriction preserves lexical fresh-ID behavior at block boundaries, checked
by the existing rebase regressions.

### Release session including kernel reuse

One [P7 batch](benchmarks/mathlib-replay.json) per client, CPUs 0–3, with
other verification jobs running. These times include independent replay,
rebuilding the environment from any reinstated admissions, and fresh export.

| Client | Cold s | Unchanged s | New binder s | Reinstated on unchanged | Reinstated on new binder |
|---|---:|---:|---:|---:|---:|
| M31 RationalAPI | 7.26 | 0.57 | 2.05 | 647 | 0 |
| M42 EqualityAPI | 27.67 | 1.23 | 4.85 | 1,755 | 0 |
| M52 PolynomialAPI | 227.49 | 5.20 | 23.73 | 2,629 | 0 |

The changed fresh-ID bound explains all three zeros. This is a deliberate
fallback, not a recommendation to increase reduction or ID limits. For
cross-process runs, see [compiled proposals](ARTIFACTS.md). The kernel's
private replay history is never written to disk.

A [second batch](benchmarks/mathlib-replay-edits.json) on CPUs 4–7 included
one further edit (`probeLocal = 0` to `probeLocal = 1`). The exact same
release binary was used, with verification still running concurrently:

| Client | Cold s | Unchanged s | New binder s | Change literal s | Reinstated on literal edit |
|---|---:|---:|---:|---:|---:|
| M31 RationalAPI | 11.64 | 0.65 | 3.03 | 1.10 | 647 |
| M42 EqualityAPI | 55.21 | 1.65 | 7.72 | 1.64 | 1,755 |
| M52 PolynomialAPI | 213.99 | 5.27 | 29.76 | 6.16 | 2,629 |

The last proof body was re-elaborated and the whole entry module was checked
by the kernel in both edit cases. It is the reserve cursor, not text length,
that matters to replay. Neither edit is a measurement of changing an imported
definition with many dependants.

### Distinct clients in one batch

`python3 tests/benchmark.py --naktam PATH --roadmap --batch --runs 1` measures
three [pairs of different clients](benchmarks/mathlib-mixed.json), including
process startup. The first trial runs separate processes first; later trials
alternate the order. No disk cache. One sample per pair on the P7 release
build, while other verification was running:

| Pair | Separate s | Batch s | Second client's reused elaboration headers |
|---|---:|---:|---:|
| M31 RationalAPI, RationalClient | 23.10 | 22.87 | 360 / 1,076 |
| M42 EqualityAPI, NameClient | 63.83 | 67.99 | 0 / 1,806 |
| M52 PolynomialAPI, PowerAPI | 432.41 | 246.55 | 2,296 / 2,570 |

None of these pairs reused a kernel admission; each second submission
required a fresh replay. The order of linked headers matters. M42 is an
example where having many of the same dependencies does **not** imply a
shared prefix, and batching can cost more than it saves.

## Verification, 2026-12-31

* `nix develop --offline .#formal -c env RUST_TEST_THREADS=4 make verify`
  passed: workspace, integration and construction tests, isolated kernel,
  frozen API and raw-access inventories, Lean proofs and audit (1,651
  theorems and definitions), all 8,203 Rust/Lean cases and formatting.
* `python3 tests/check.py --naktam PATH --batch --cache --jobs 6` in Mathlib,
  with temporary private XDG directories and the P7 release executable
  `2714e31f6984ddac138285b42425c743ca01379a79439930fef6affff2fb820f`,
  passed all 979 files in default and explicit reduced replay: 634 positives,
  337 invalid-evidence rejections, 8 known limitations, 111 client evaluations
  and all 13 original corpus hashes. No `.nk` files changed. Total wall time
  was 2,429.367 seconds with other work running, not a controlled comparison.
* After additional test-only edits, a fresh release build had identical
  allocated ELF sections but different symbol tables. It correctly missed
  the earlier build's cache on M31, then restored 659 proposals on its own
  second run and independently replayed all 662 headers both times.

## Follow-up: cold conversion and reordered imports

Sampling `EqualityAPI` on the pre-follow-up release found the elaborator's
reducer on 2,619 of 3,689 sampled stacks, unification on 1,819, and the
arithmetic transport check on 648. These inclusive counts overlap. The
application checker and the enclosing judgment can both compare an inferred
result whose implicit parameters were solved by argument checking. Looking
only at the unmodified term sent even these solved constraints to full
normalization. Substituting known solutions before the existing bounded
congruence probe avoids this work. A separate experiment making the probe
unfold named globals delivered little additional benefit and was discarded.

The two M42 clients start with `Std.Logic` and `Std.Bool` respectively.
Their first 1,766 declarations form the same modules in different orders.
The eager prefix test used to stop at zero. At this stage both directions restored
1,766 proposals and **zero** kernel admissions. To compare pre-erasure
bodies, types, spans, fresh counters and exported terms against a separate
empty session for every step, run from the compiler checkout:

```sh
export CENSUS_MATHLIB=$(cd ../naktam-mathlib && pwd)
m=$CENSUS_MATHLIB/tests/research/m42
CENSUS_SERIES=$m/EqualityAPI.nk:$m/NameClient.nk:$m/EqualityAPI.nk \
  cargo test --locked --release -p naktam-verify --lib production_series -- --ignored --nocapture
```

This optional differential test passed for the series above. Workspace
regressions also exercise the same path with a generated data eliminator,
automatic arguments, an invalid proof, a changed body, a scope change, and
an out-of-order reference without a linker edge. That earlier policy excluded partial overlap; see [P8](#p8-dependency-closed-imports)
for the current policy.

### Paired release measurements

[Raw trials](benchmarks/mathlib-followup.json) compare the P7 workspace
build (`previous`) with the two changes above (`updated`), not against the
original repository HEAD. Each pair ran consecutively with matching CPU
sets; execution order reversed on alternate trials. No persistent cache.
The first series used CPUs 8–11 for two trials of the M42 batch and cold
M31/M52. The second used CPUs 0–3 for six more cold M31 and four cold M42
trials. The table uses median wall seconds across **all** pairs for each
workload. Builds, verification and other checks were running concurrently.

| Workload | Pairs | Previous s | Updated s | Less wall time |
|---|---:|---:|---:|---:|
| M31 RationalAPI, cold | 8 | 4.96 | 4.68 | 6% |
| M42 EqualityAPI, cold | 4 | 25.06 | 17.97 | 28% |
| M52 PolynomialAPI, cold | 2 | 190.54 | 122.06 | 36% |
| M42 EqualityAPI then NameClient, entire batch | 2 | 62.20 | 36.79 | 41% |
| NameClient alone within that batch | 2 | 29.59 | 7.87 | 73% |

For cold rows use the Mathlib runner's `measure_reduced` (fresh process,
including startup). For the M42 batch, time the following command from
Mathlib, redirecting both output streams; the second entry uses the CLI's
internal `elapsed_us` rather than timing a separate process:

```sh
"$cli" check --reduced --batch --timings --library Mathlib="$PWD" \
  tests/research/m42/EqualityAPI.nk tests/research/m42/NameClient.nk
```

The second entry's elaboration fell from 24.38 s to 0.29 s; the remaining
cost is largely independent replay and export. M31's small gain is noisy,
and one M42 cold run regressed. For M52 both paired trials improved, but
peak RSS remained about 1.02 GiB and absolute times varied substantially.
These figures are not latency guarantees or evidence of lower memory use.

### Follow-up verification

`make verify` in the offline formal shell passed, including construction
integration, kernel boundary checks, the 1,651-definition/theorem audit and
all 8,203 Rust/Lean comparisons. The release verifier suite passed 208 tests
with 13 opt-in probes ignored; `production_series` above was run separately.
The release CLI (`updated` in the raw trials) passed Mathlib with a new
private cache, `--batch --cache --jobs 6`: 979 files in both replay spellings
(634 accepted, 337 negative controls, 8 known limitations), 111 evaluations
and 13 original hashes. Total time was 1,312.799 s. The Mathlib runner now
uses the same job limit for separate fresh `eval` processes, so do not
attribute the full-suite time difference to compiler changes alone.

## P9: demand-driven comparison across named functions

The result type of an application may contain meta **syntax** even when
there are no unknowns left to infer. The previous checker forced the whole
goal in that case before `guide_result`, and the closure machine treated all
named heads as opaque. The new path substitutes known solutions first, skips
result guidance only when none remain to solve, and keeps eligible named
goals delayed. Direct comparison works under products and applications.
Repeated variables in a function body still refer back to the argument's
original closure and can reuse its forced head.

When the heads differ the machine now opens ordinary functions and applied
specializations, carrying pending argument closures through each unfolding.
The definition starts in the empty scope, not the caller's scope. Equal
names stay opaque: compare the ordered arguments instead. No general
normal forms, solved variables or conversion results are cached across
queries. Compact arithmetic and list workers, private operations, recursors,
unsolved variables, residual cases and certificates are not new computation
rules. The existing depth/work budgets bound this optimization; an
inconclusive result leaves ordinary unification, transport and replay in
charge. In particular, this is not a replacement for kernel conversion.

An initial version unfolded arbitrary value aliases. It changed the M22
`SumReplay` diagnostic and looked through a cached text alias in the dirty-read
regression. That version was discarded. The final restriction preserves both
tests without changing the expected failures. Before P10, the release verifier
suite passed 210 enabled tests, as did an 18-file Mathlib subset covering
M18, M23, the replay reproducers, M37 missing evidence and M42 reflection in
both spellings. The P10 tests additionally check isolation of modified proof
endpoints in previously admitted applications, edited-vs-clean alias results
and complete fresh-vs-incremental M42 proposals in both orders.

For allocation measurements, the P10 boundary review and limitations, see
[shared application spines](SHARED-SPINES.md).
