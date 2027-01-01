# Rust reduction roadmap

See [Build](../BUILD.md) for native continuations, typed persistence, dynamic derivations, catalog compatibility and the acceptance suite.

**Complete through Kernel XXXII.** The [kernel interface](../crates/verify/TRUST.md#frozen-interface-kernel-xxxii)
is frozen. Future changes to trusted rules require review against the
[rule audit](../crates/kernel/AUDIT.md), not just updated snapshots.

The goal is a small logical kernel, not the fewest Rust lines. Measure what
Rust can make replay accept. Track runtime behavior separately: removing an
execution-time recognizer does not necessarily reduce logical trust. See the
[trust inventory](../crates/verify/TRUST.md) for the current boundary and the
[Lean development](../formal/README.md) for what has actually been proved.

## Milestone history

- `296e559` (XIII–XVI): arithmetic and list computation contracts, checked
  length specialization and bootstrap-derived equality erasure layouts.
- `6b22345` (XVII): [executable export](../crates/core/src/term.rs) records
  unused arguments. The [evaluator](../crates/eval/src/lib.rs) reads closure
  metadata rather than scanning recursive handler bodies.
- XVIII: `Term::into_code` now projects saturated `#subst` to its payload.
  One execution rule moved out of `Machine::eval`; replay rules, assumed
  signatures, compact shortcuts and checked library operations are unchanged.
  [Lean](../formal/Naktam/Erasure.lean) proves `stripTransport_observation` for
  pure terms. [Transport tests](../crates/cli/tests/transport.rs) cover graphs.
- XIX: the [host registry](../crates/kernel/src/interface.rs) installed 11 operations
  from 21 checked primitive layouts. Partial calls retain the remaining slots
  instead of looking up a mask by name on every argument. `Host.partial_apply`
  proves split calls select the same operands. Logical trust is unchanged.
- XX: [generic elimination](../crates/eval/src/eliminate.rs) is separate from the
  two literal loops. Dispatch checks constructor identities. Both loops remain
  trusted for execution; no logical rules or assumptions changed. Lean proves
  `Arithmetic.loop_rec` and `Lists.loop_rec` and checks evaluator fixtures.
- XXI: [integer contracts](../crates/verify/src/arithmetic.rs) publish operation
  tags to the evaluator. Conversion and execution share one literal dispatcher.
  `Arithmetic.literal_correct` covers saturation, neutral operands and all four
  modeled recursions. The four shortcuts and assumed signatures are unchanged.
- XXII: the [list contract compiler](../crates/verify/src/contracts.rs) derives
  worker roles and four terminal results instead of relying on names and a
  flag. Both fast paths remain trusted. Lean generalizes `loop_of_contract`
  and `length_of_contract` to arbitrary terminal tables, all 16 cross-checked.
- XXIII: [conversion](../crates/kernel/src/normalize.rs) controls fuel and logical
  steps separately from [representation](../crates/kernel/src/representation.rs).
  No shortcut left the trusted base. `Converts.after_steps` is conditional on
  modeled reductions. Mixed reflexivity goals agree in four shortcut settings.
- XXIV: [list calls](../crates/core/src/compact.rs) now use one saturation,
  operand and traversal decision. Conversion and execution read handler ranges
  and scrutinee positions from the same replayed layout. Rust tests distinguish
  partial, open and blocked calls. Lean compares the dispatcher and actual
  list equality executions with `Lists.scan` and `Lists.guarded`.
- XXV: four row assumptions became checked row operations
  and schema functions (since removed). Two transfer assumptions
  took their place: **21 → 19 signatures, 11 → 10 executable bindings**.
  Replay checked overlay schedules against actual patch keys. Symbolic reads
  through known writes were trusted at that point. `Rows.Fits.transfer` covers arbitrary
  paired labels and `Rows.transfer_overlay` covers complete identity schedules.
- XXVI: [checked map reads](../crates/verify/src/map-reads.nk) now apply `probe`
  themselves. Elaboration specializes the manifest binder before replay.
  Checked predicates originally expressed both patch obligations. The two
  host operations, 19 assumptions and six shortcuts remained. Lean covers
  probe results and manifest preservation; graph fixtures
  check hits, misses and simultaneous replacement.
- XXVII: [checked comparators](../crates/verify/src/comparators.nk) supply the
  five operand types and text prefix wiring. Selection now uses their
  signatures, not a Rust list of comparable types. Prefix and contextual
  concatenation remain distinct assumptions; counts are unchanged. Lean's
  `Lists.textEq_correct` covers plain character lists, not contextual text.
- XXVIII: one [interface](../crates/kernel/src/interface.rs) classifies 19
  assumptions, grants execution to ten and gates five pure reductions on
  installed layouts. The evaluator no longer has a separate registry. Lean's
  `Host.operand_count` and single-slot mutations check the arity boundary.
- XXIX: [naktam-kernel](../crates/kernel/src/lib.rs) compiles and tests without
  elaboration, evidence search or lowering. A trusted prefix is still required;
  `Verified` stays in the verifier. No rule or assumption was removed. Direct
  submissions to the standalone crate now supply Lean judgment fixtures.
- XXX: the [rule audit](../crates/kernel/AUDIT.md) traces all acceptance paths
  and their gaps. `recheck_sealed` replaces detached opaque admission with
  replay of a whole signed batch and a second, opaque interface check. No
  signature or logical rule was removed; one bootstrap authority was narrowed.
- XXXI: [ordered proof batches](../formal/Naktam/Batch.lean) now have a
  well-formed interface and typed closing substitution on success. `Batch.client`
  preserves dependent judgments when inserting the implementations. Rust and
  Lean also compare opaque clients. No production trust change.
- XXXII: [surface](../crates/kernel/surface.txt), [assumption and shortcut](../crates/kernel/assumptions.txt)
  and [dependency](../crates/xtask/src/kernel.rs) checks guard against expansion. Reduction
  steps and fuel are private. Negative tests cover new authority, malformed
  primitive calls, binder modes and transport operands. No assumption or
  shortcut was removed by the freeze. The boundary then had **19 assumed
  signatures, 10 executable bindings, four integer and two list shortcuts**.

### After the freeze: GADT records

Source records now use [checked products](../crates/verify/src/product.nk).
After adding workspace execution and standalone image publication,
removing `#row.transfer` took the interface from **32 to 31 assumptions**,
**22 to 21 executable bindings** and **five to four host reductions**. It
removed a rule, not just a frontend call. No new assumption, recognizer,
logical rule or compact shortcut replaced it.

The [machine signature](../crates/verify/src/product-host.nk) now accepts GADT
routines and tokens directly. Only the second domain of `linuxX86_64`
changed. The intermediate `compile`, `map`, `routine` and `token` adapters
were deleted. Counts at this step were **31 assumptions, 21 executable bindings and
four host reductions**. No logical rule, kernel recognizer or compact
shortcut changed. [Replay tests](../crates/verify/src/kernel/tests.rs)
check both nested types; the Lean host-mask comparison is unchanged.

`independent` now returns a product directly instead of a private schema
record. This changes only its result type and removes the checked `#abi.both`
conversion. The [shared runtime builder](../crates/eval/src/residual/product.rs)
constructs the pair using the existing product constructors. No host operation
returns a schema record. Counts, kernel rules, recognizers, compact shortcuts
and the Lean operand-mask comparison are unchanged. The constructor layout
is an execution obligation, tested in both the evaluator and native runtime.

`#map.replace` now takes the patch product itself. Its mask changed from
`IIIPPEE` to `IIIPEE` without changing the two runtime operands. A [checked
layout](../crates/verify/src/layout.nk) computes the keys and homogeneous
payload, replacing `Existing` and `Uniform`. No new assumption, kernel rule,
recognizer or shortcut was added. [Lean](../formal/Naktam/Rows.lean) models
layout order, element typing and manifest preservation. The [audit](../crates/kernel/AUDIT.md)
records the runtime obligations.

`#nix.node` now shares the [homogeneous layout](../crates/verify/src/layout.nk)
with `#map.replace`. Environment values are `Text` by construction, leaving
only the checked [key policy](../crates/verify/src/build-policy.nk) as an
obligation (`IPPEEEEEEE` → `IPEEEEEEE`). No executable host signature uses
schema records. Counts and shortcuts are unchanged.

Mixed `Store`/`Drv` inputs now use a [checked product argument](../crates/kernel/AUDIT.md#mixed-input-entry)
instead of rewriting `main` around a primitive record. The [same builder](../crates/core/src/product.rs)
assembles literals and symbolic inputs. Replay checks the complete argument,
including slot identity, against the manifest. The [surface check](../crates/verify/tests/kernel_api.rs)
now covers this shared builder. No assumptions, reduction rules or compact
shortcuts changed in this step.

**Primitive records removed.** The private schema library and its four
remaining assumptions (`Schema`, `Record`, `#row.schemaKeys`, `#row.write`)
are gone. No `Row`, `Record` or `Proj` variant remains in the core. The
[registry](../crates/kernel/src/interface.rs) now has **26 assumptions,
21 executable bindings and two host reductions** after [unifying the identity carriers](DERIVATIONS.md). Only plain text prefix
and concatenation reduce at the host boundary. The four integer and two
list shortcuts are unchanged. See the [trust inventory](../crates/verify/TRUST.md#removal-of-primitive-records)
and [rule audit](../crates/kernel/AUDIT.md#removal-of-primitive-records).

## Verification history

`nix develop .#formal -c make verify` passed at each checkpoint. Rust counts
are workspace passes before integration; the ignored fixture exporter runs
separately during cross-checking. Integration checks 21 Naktam programs and
the package entry, staged IO, project compatibility and mixed-object
interchange. The final gate also tests the kernel without frontend features.

| Kernel | Rust passed | Rust/Lean agreed | Lean audited |
| --- | ---: | ---: | ---: |
| XVIII (baseline) | 261 | 7,111 | 1,398 |
| XIX | 263 | 7,161 | 1,402 |
| XX | 265 | 7,168 | 1,404 |
| XXI | 267 | 7,239 | 1,437 |
| XXII | 268 | 7,687 | 1,466 |
| XXIII | 271 | 7,751 | 1,467 |
| XXIV | 273 | 7,758 | 1,467 |
| XXV | 275 | 7,851 | 1,481 |
| XXVI | 276 | 7,866 | 1,492 |
| XXVII | 278 | 7,873 | 1,497 |
| XXVIII | 280 | 7,922 | 1,498 |
| XXIX | 282 | 7,931 | 1,498 |
| XXX | 283 | 7,949 | 1,498 |
| XXXI | 284 | 8,001 | 1,556 |
| XXXII | 288 | 8,016 | 1,556 |

## XXIV reassessment

XVIII–XXIV reduced duplicated decisions, **not the set of logical rules**.
At XXIV all 21 assumptions remained: seven carriers, three schema observations,
and eleven executable bindings (two row, two map, two text, three graph, two
native). Map replacement and record overlay shared an implementation. Four
integer and two list shortcuts still affect conversion. Ordinary computation
uses no theorem rewrites. Literal constructor views, open integer steps,
symbolic row selection and concrete primitive reductions were flagged for review.
The arithmetic dispatcher and list terminal table replace consumer-side name
tests; their contract compilers and literal-layout checks remain trusted.
Execution still has two compact recursor loops and five checked wrapper
layouts. No new operation became entirely library-defined in this phase.

The decision at XXIV was to keep eight checkpoints with these priorities:

- **XXV–XXVI:** reduce row assumptions first. Then remove elaborator assembly
  of the probe continuation and put the read and update interfaces behind
  checked map definitions. Do not erase membership obligations or turn an
  opaque manifest into an enumerable runtime argument.
- **XXVII–XXVIII:** retain plain prefix observation and contextual concatenation
  unless a smaller interface preserves reference identity. Move comparator
  wiring into checked code and make host registration and erasure exhaustive.
  Don't count aliases or a single opcode with the same cases as a reduction.
- **XXIX–XXX:** enforce an import boundary between replay and elaboration,
  including declaration state, then trace each surviving rule to its precise
  acceptance conditions, failure tests, and proof coverage or gap.
- **XXXI–XXXII:** use that audit to choose missing logical correspondence
  cases. Freeze the replay inputs, assumed interfaces and shortcut inventory
  with executable expansion checks, not a line-count target. No second checker
  or forced unification of pure conversion with graph-building execution.

## Milestones

### 1. Simplify execution

- [x] XVIII — Move private substitution erasure into executable export.
- [x] XIX — Consolidate executable operation dispatch and checked host layouts.
- [x] XX — Separate generic elimination from compact representation optimizations.

### 2. Reduce trusted computation

- [x] XXI — Consolidate compact arithmetic computation contracts.
- [x] XXII — Generalize compact list computation contracts.
- [x] XXIII — Separate logical conversion from representation-specific optimizations.
- [x] XXIV — Reduce duplicated normalization and execution rules. **Audit progress and revise the plan.**

### 3. Minimize compiler-supported operations

- [x] XXV — Reduce primitive record and schema operations.
- [x] XXVI — Move remaining known-map policy into checked Naktam.
- [x] XXVII — Minimize text and comparison primitives.
- [x] XXVIII — Consolidate the host interface and its assumptions.

### 4. Establish the kernel boundary

- [x] XXIX — Physically isolate the logical kernel from elaboration.
- [x] XXX — Audit every remaining trusted Rust rule.
- [x] XXXI — Expand formal correspondence across the remaining logical fragment.
- [x] XXXII — Freeze the minimal kernel interface and add regression checks against expansion.

## Reviewing future changes

Record before/after counts or named changes for **trusted Rust rules, assumed
primitive signatures, library-specific Rust recognizers, trusted compact
shortcuts, operations implemented entirely in checked Naktam, and corresponding
Lean proofs**. Distinguish rules removed from rules relocated. A checked
specification alone does not remove a shortcut from the trusted base if replay
still relies on it. Prefer deletion when no replacement is needed.

Update the trust inventory, add relevant regressions and Rust/Lean comparisons,
run the verification gate and record any change to the boundary. Follow
[AGENTS.md](../AGENTS.md): no new keywords; prefer existing expressions and checked
library functions. Discuss breaking grammar changes before migrations.

**Scope of completion:** replay owns the logical rules for sorts, dependent
functions, inductives, elimination, equality and conversion. Any remaining
representation shortcuts or host assumptions are explicit, justified and
regression-tested. New library policy should not require new kernel rules.
Parsing, elaboration, editor support, efficient storage, native compilation
and Nix integration can remain in Rust. A machine-checked proof of the entire
Rust implementation is a separate research project, not a condition for XXXII.
