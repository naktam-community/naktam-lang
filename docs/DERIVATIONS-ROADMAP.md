# Derivation redesign roadmap

**D0–D5 implemented and verified within the existing trust boundary.** Checked allocation replaces constructor
dispatch. The kernel still reserves `drv` and `package`; the frozen `Ref`
layout and trusted rules are unchanged.

## Already landed

| Checkpoint | What it establishes |
| --- | --- |
| `8a0487f` — typed references | An import can attach a checked reader to an identity. Returning one `Ref a` from `Build` publishes it as `default` without an extra producer. |
| `c648fd3` — records and identities | `Std.Build.Drv` is an editable four-field record. The private `#identity.Handle` family already separates artifact and producer identities. The [Lean model](../formal/Naktam/Identity.lean) distinguishes a selection by both producer and label. |
| `431ce07`, `d1d064c` — entry boundary | Construction requires one `main = computation` of type `Build a`. Only typed imports select pins. The private replay binder is not a source parameter. Pure evaluation and proof checking remain separate. |

This is valid **today**:

```haskell
!{ page : Ref Text = "article" }
main = pure page
```

The target is to keep that entry unchanged. A user should also be able to
assemble an extended `Drv` with ordinary record operations, derive it once,
and share the resulting references. `Drv` should mean the **description**,
never both a description and a producer. An imported producer need not have a
recipe available. A `Ref a` carries an identity and an interpretation, not a
promise that a `.drv` file contains a recoverable Naktam computation.

## D0 — Repeatable pre-migration baseline

Run `nix develop .#default -c bash -ec 'cargo build --locked -p naktam-cli; python3 tests/derivation_baseline.py'` before and after each migration.
At `523eff1` plus the D1 fixture, debug CLI median of three checks including
reduced replay (not isolated replay time): `examples/main.nk` 0.726 s, 2 nodes,
2 exports; `tests/build/recipe-dependencies.nk` 0.261 s, 7 nodes, 9 exports.
`examples/native.nk` emitted 852 bytes. Times are local observations, not thresholds.

## D1 — Pin down dependency behavior before widening `derive`

The [shared fixture](../tests/build/recipe-dependencies.nk) exercises a helper,
rename-only control, independent removal of the builder dependency and `dev`,
removal of a source from argv alone and from all fields, and a combined edit.
The symbolic graph, [native continuation with a recording client](../crates/cli/tests/build.rs)
and explicit registration in `tests/objects.sh` passed for the seven variants.
Registration substitutes the actual source path into the literal. The native
check covers emitted recipe inputs, not real RPC publication or forwarding.

Today [contextual text](../crates/eval/src/lib.rs) carries structured parts;
[registration](../crates/nix/src/lib.rs) collects dependencies while rendering
them. A record of plain strings would lose that information. **Keep one source
of truth:** derive the edges from the final fields, not a second, manually
synchronized `inputDrvs`/`inputSrcs` list. If a real recipe needs an edge that
no field uses, first add a failing example and design a typed dependency for
that case. Never infer one from the spelling of a path.

| Observation | Required result |
| --- | --- |
| Direct source and literal with the same path | Only the typed source contributes an `inputSrcs` edge. |
| Tool and repeated library selections | `inputDrvs` requires the tool's `out` and the library's exact set `{out, dev}`. Repeated uses stay in argv but do not duplicate requirements. |
| Override the only `dev` use | Drop `dev`, retain `out`, and leave the original recipe unchanged. |
| Forward the library and its selected `out` | Preserve two distinct export kinds backed by the same producer. Forwarding alone adds no consumer node. |

**Done when:** the symbolic graph, a continuation after a deferred read, and
`nix derivation show` after explicit registration agree on these cases.
Extend the [backend tests](../crates/cli/tests/backends.rs) and the
[interchange suite](../tests/objects.sh). Use the existing checked adapters
as the baseline; record which cases cannot yet go through `B.derive`.

## D2 — Accept extended recipes through checked Naktam functions

[`B.derive`](../Std/Build.nk) and [`Producer.derive`](../Std/Producer.nk)
request `B.Adapter` evidence. A dictionary alone could not infer the element
of `args = []` or invert the private environment layout. The elaborator now
specializes [the existing checked adapters](../crates/verify/src/build.nk)
for a concrete row. It recognizes the
evidence type, not a function name. No new trusted operation is involved.

The typed helper tests cover the six shapes, computed environments, empty lists,
partial application and imported wrappers. Named derivation inserts the
contract's output names and requires a fresh `outputs` field.

**Done when:** callers can use checked Std derivation helpers for each of the
six shapes without spelling `drv` or `package`, including computed and aliased
environment rows. Literal records, partial applications and imported wrappers
must preserve the same validation. Unknown fields, reserved environment keys,
invalid combinations and undeclared selections fail before registration.
Deriving one multi-output recipe produces one node; projecting another view
adds none.

**Status:** complete for the six checked adapter shapes. The remaining `drv` and
`package` constructor spellings are reserved but no longer dispatch to adapters.

## D3 — Give every public identity use a typed replacement

`Producer.assume` and `Producer.derive` now retain the contract and a single
identity in a private constructor. `Producer.views` returns a `Build` computation yielding a plain row, not
proof of origin. The type indexes names and row, not the contract value.

Inventory uses in [artifact readers](../Std/Artifact.nk),
[producer contracts](../Std/Producer.nk), [persistence](../Std/Persist.nk),
[interchange](../Std/Interface.nk) and the catalog. Separate these cases:

- A consumer needs a file, directory, executable or decoded value: import a
  `Ref a` with the appropriate checked reader. Forwarding must not run it.
- A consumer needs a whole producer to select several outputs: supply a
  checked producer view that retains the producer and the declared layout.
  Require a private constructor retaining one identity; project an ordinary
  row separately. Reject spliced rows, swapped identities and structural
  lookalikes as evidence of a coherent producer.
  Do not coerce a selected artifact back to its producer. An imported layout
  is a provider assertion, not evidence from inspecting the store.
- A computation returns several results: use a record of references for fixed
  labels or typed `ExportRef` entries for computed labels. Preserve the
  difference between exporting a whole producer and explicitly selecting
  `out`. `Objects` is not an implicit construction input.

**Done when:** a provider and a separate consumer round-trip a direct source,
a whole producer, `out`, `dev` and two aliases using only typed imports and a
shared interface. Reject incompatible reader types and mismatched framed `Saved` codecs
at checking. A plain `Ref a` does not prove an encoding. Validate contents
on load where possible; unrelated declarations reusing a lock key cannot be
identified from the lock alone.
No public constructor can manufacture an identity from text or a recipe.

**Status:** complete for static interchange. The provider/consumer fixture in
`tests/objects.sh` preserves the whole producer, `out`, `dev` and aliases;
selected artifacts and direct stores are rejected where a whole producer is
required. The catalog and provider realization checks passed separately.

## D4 — Migrate callers and delete the old surface

**D4a:** Migrate embedded Std first, then `pkgs/`, examples, generated clients and
fixtures. Replace `package`/`drv` calls with the D2 interface and compare graphs and registrations.

Embedded Std, the package helpers, the application example, composition/build
fixtures and review-scale generator now use checked helpers. Rejection
tests cover the former constructors and bare identity imports.

**D4b:** Discuss the import grammar change before migration. Retire the
[spelling-based dispatch](../crates/verify/src/records.rs) once no client
needs it. Remove the public prelude `Store` and producer `Drv` aliases, raw
artifact import forms and redundant `Recipe` spelling. Keep `Std.Path.Store`
(the path root), the private identity indices and backend identity kinds
separate from this source cleanup. Add no keywords.

**Done when:** examples and catalog clients use `Drv` only as recipe data,
old forms have rejection tests, and parser, highlighting, LSP, CLI diagnostics
and docs agree. Retain low-level replay tests for forged handles, swapped
slots and changed kinds. No fallback may expose the whole lock.

## D5 — Verify the same construction across execution paths

Compare the D1 fixtures and representative catalog projects before and after
migration: graph nodes, exact output selectors, registered dependencies,
sharing, selected-only builds, worker captures and frozen/review results.
Measure checking and replay time and native image size on the same inputs.
Investigate differences rather than updating snapshots to make tests pass.

- `nix develop .#default -c make test-staging test-composition test-review test-frozen test-projects`
  checks symbolic behavior. Checking and evaluation must not query Nix, read
  host artifacts or execute staged IO.
- `nix develop .#formal -c make verify` covers reduced replay, kernel boundary,
  Lean correspondence, integration and interchange without Nix-language
  evaluation. Registration (`add`) and realization (`build`) remain explicit.
- `nix develop .#rpc -c make test-dynamic` exercises deferred publication on a
  [provisioned private store](../BUILD.md#verification). Report missing signed
  toolchain closures as a blocked gate, not a pass. Run the catalog realization
  and provider substitution suites there as separate acceptance checks.


**Trust gate, at every step:** no new trusted rule is planned. If a change
would affect the [frozen interface](../crates/verify/TRUST.md#frozen-interface-kernel-xxxii)
or [rule inventory](../crates/kernel/AUDIT.md), stop for a separate design and
formal review before implementation. The existing Lean identity model does
not prove dependency extraction or backend correctness.

**Current migration status (2026-12-26).** Tests reject bare `Store` and `Drv`
imports, unsupported `Nat` imports and legacy constructor calls. Qualified raw
artifact imports are rejected through checked reader inference. Removing kernel `SPECIAL`
reservations is outside this source migration pending trust review.

The full offline D5 command passed after the StoreRef migration, including
staging, composition, review, frozen, and project checks. `make test-dynamic`
passed the nested, RPC, module, and document suites, including all ten
unchanged-input comparisons. `make verify` passed workspace tests, integration,
object interchange, kernel boundary, Rust/Lean comparison, and both formatters.

The D0 rerun measured 0.887 s for main (2 nodes, 2 exports), 0.792 s for
recipe dependencies (7 nodes, 9 exports), and 852 native bytes. See the paired comparison below for the
dependency-fixture check-time regression.

Examples, package entry points and construction fixtures now import artifact
references rather than raw `Object.Store`. After migration, 29 symbolic CLI
checks with reduced replay, all four project tests, document persistence, and
both symbolic and deferred final-field dependency tests passed.
The linker now applies the checked reader to every store or selected output,
including local type aliases. Whole producers pass through unless an explicit
`Ref a` asks for a checked view. Direct field captures retain the delayed
value and its reader instead of serializing unrelated row fields.

After removing raw artifact import fallback, all 75 build tests and 27 review
tests passed, including exact capture of two projections from different rows.
`make kernel-boundary crosscheck` passed (8,099 Rust/Lean cases). The provider
substitution suite `tests/libraries.py` realized libpng with split, direct and
native zlib inputs. Both split and single-output clients now bind `Z.split`
before projecting its fields. The graphics regression also checks that the
single-output provider exports both views from `zlib^out` without its recipe.

`tests/unified.py` passed with all 15 installed products, including local,
shared and simultaneous provider substitutions. The baseline now asserts the
original graph counts and compares an empty export with and without importing
`Std.Build`. During concurrent verification the empty entry took 0.802 s
without that import and 2.402 s with it, versus 2.221 s for the seven-producer
fixture. The import alone reproduces a large check-time increase; these noisy
measurements do not isolate kernel replay or establish performance parity.

### Paired D5 comparison

Temporary debug builds timed `Checker::elaborate` and `kernel.recheck`
separately, without skipping replay. Medians of three alternating checks
under concurrent load, in milliseconds (not thresholds):

| Entry | Elaboration, 523eff1 → current | Reduced replay, 523eff1 → current |
| --- | ---: | ---: |
| `examples/main.nk` | 811 → 761 | 225 → 248 |
| `tests/build/recipe-dependencies.nk` | 57 → 848 | 69 → 309 |

The D1 file was not in `523eff1`. For that comparison the old compiler used
an equivalent fixture with prelude identity names, `drv`, contextual `.out`
and raw source paths instead of importing Std.Build. With the same relative
entry paths and pins, both pairs of `graph` JSON outputs matched byte for
byte, including source locations. Both elaboration and replay contribute to
the D1 slowdown; the empty-import control above measures the cost of bringing
in the checked library without allocating producers.
