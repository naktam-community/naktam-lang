# Derivation redesign roadmap

**Next: prove that editing a recipe preserves exactly the dependencies it still
uses.** Then widen `derive` to cover extended records, migrate clients, and
remove the public identity aliases and special recipe calls. This is a WIP
migration: change callers in the same series rather than adding a compatibility
mode. The [identity design](DERIVATIONS.md) explains why a recipe cannot double
as a producer handle.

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

## D1 — Pin down dependency behavior before widening `derive`

Start with one consumer fixture. Give it a direct source, a tool used as the
builder, and one library used through both `out` and `dev`. Put one use only
in `env`, repeat another in `args`, and include a path-looking literal. Pass
the recipe through a helper and `override` before deriving it.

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

[`B.derive`](../Std/Build.nk) currently takes exactly `B.Drv`; adding `env`
changes its type. [`Producer.derive`](../Std/Producer.nk) takes the same base
record and gets output names from its contract. Meanwhile `drv` and `package`
use [field-set dispatch](../crates/verify/src/host.rs) to choose among
[six checked adapters](../crates/verify/src/build.nk).

1. Turn the current `unexpected field` error at `.env` for
   `B.derive B.file (B.withEnv vars spec)` into a regression test. Add the
   named-output counterpart. Cover literals, computed rows, aliases, partial
   application and imported wrappers, including an empty argument list.
2. Try an ordinary checked record adapter or dictionary first. Normalize the
   supported combinations of base fields, environment, fixed hash and outputs
   once. Keep the existing exclusions, including fixed hash plus multiple
   outputs. A multi-output contract must be the sole authority for its names.
3. If inference fails, isolate the smallest general record or dictionary
   limitation. Do not teach Rust to recognize a function called `derive`.

**Done when:** the D1 fixture uses public derivation functions, all six shapes
have positive tests, and unknown fields, reserved environment keys, invalid
combinations and undeclared selections fail before registration. Deriving one
multi-output recipe produces one node; projecting another view adds none.

## D3 — Give every public identity use a typed replacement

Inventory uses in [artifact readers](../Std/Artifact.nk),
[producer contracts](../Std/Producer.nk), [persistence](../Std/Persist.nk),
[interchange](../Std/Interface.nk) and the catalog. Separate these cases:

- A consumer needs a file, directory, executable or decoded value: import a
  `Ref a` with the appropriate checked reader. Forwarding must not run it.
- A consumer needs a whole producer to select several outputs: supply a
  checked producer view that retains the producer and the declared layout.
  Do not coerce a selected artifact back to its producer. An imported layout
  is a provider assertion, not evidence from inspecting the store.
- A computation returns several results: use a record of references for fixed
  labels or typed `ExportRef` entries for computed labels. Preserve the
  difference between exporting a whole producer and explicitly selecting
  `out`. `Objects` is not an implicit construction input.

**Done when:** a provider and a separate consumer round-trip a direct source,
a whole producer, `out`, `dev` and two aliases using only typed imports and a
shared interface. Wrong reader kinds and mismatched codecs fail checking.
No public constructor can manufacture an identity from text or a recipe.

## D4 — Migrate callers and delete the old surface

Migrate embedded Std first, then `pkgs/`, examples, generated clients and
fixtures. Replace `package`/`drv` calls with the D2 interface and retire their
[spelling-based dispatch](../crates/verify/src/records.rs) once no client
needs it. Remove the public prelude `Store` and producer `Drv` aliases, raw
artifact import forms and redundant `Recipe` spelling. Keep `Std.Path.Store`
(the path root), the private identity indices and backend identity kinds
separate from this source cleanup. Discuss the import grammar change before
migrating it; add no keywords.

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
