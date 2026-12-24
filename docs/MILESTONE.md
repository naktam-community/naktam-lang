# Unified Build and native execution — implementation record

The previous API returned inert `Step` fragments, so a bind discarding the
fragment lost the effect. The new API replaces these with
`Build` effects scoped by a workspace callback. No syntax change. A computation
not sequenced has no effect; sequencing the same description twice performs
it twice; binding once and sharing its result performs it once. A failed action
stops the workspace. Only publication introduces an immutable identity; a
subsequent load never re-executes the workspace in a discovery prefix.

## Migration checkpoints

- **N1–N2:** `Std.Scope` introduces a checked workspace callback and `Unit`.
  This step adds the private `#nix.workspace` execution
  telescope (30 → 31 signatures, 20 → 21 executable tags). No new logical
  rules, conversion shortcuts, grammar forms or proof authorities. Only the
  embedded library is linked to the handler. Scope identities are local to
  evaluation, never part of a derivation key.
- **N3–N7:** replayed functions and captured values lower to a private call
  IR and then Cranelift. The Rust runtime is built once with the compiler.
  The internal linker installs code and literals into a self-contained PIE.
  See [the ABI](../BUILD.md#continuation-abi-v1). The 14-test Build corpus ran
  against the generated-Rust backend before removal and against the direct
  backend, including reference comparisons. Both also produced the same
  ABC and AC module results and the same named and nested read values.
- **N8–N11:** the native workspace runtime handles local file operations,
  structured commands and publication. A dynamic generator schedules a
  workspace as a child, never as part of the restartable prefix. The catalog
  has 31 nodes (formerly 46); selecting tree registers four native builders
  and three source fetches. The upstream GNU sed build exposed a missing
  parent directory during local copy; the corrected runtime creates parents
  for work and output destinations.
- **N12–N13:** retired the Step and generated-source paths. Machine-specific
  syscall and fork-pool stress fixtures are private to `tests/machine`.
  Graph and inspection report structured effects and dependency groups,
  with locations for main and directly referenced project definitions.
- **Standalone publication:** `Std.Machine.publish` wraps a private
  `#nix.publishImage` execution telescope (31 → 32 signatures, 21 → 22
  executable tags). `examples/native.nk` now uses `Objects -> Build Objects`.
  Standalone extraction and explicit store realization share the same ELF.

## Verification

- `make verify` (including `make test` and `make kernel-boundary`): 310
  Rust workspace tests passed, 1 fixture exporter ignored in the ordinary
  run and executed by the cross-check. Lean audited 1,556 definitions and
  theorems; 8,083 Rust/Lean cases agreed. Integration and object interchange
  included byte-identical native extraction and store realization, a
  150,000-byte capture and local/stored compilation.
- `make compiler-equivalence` and `make native-independence`: 16 Build tests
  with caching disabled, restricted-PATH registration, ELF checks and
  standalone execution after deleting project sources.
- `make test-dynamic`: Nix 2.36.1, fresh private store. The default 2.35.6
  client cannot run the RPC gate. No system daemon changes required.
- `python3 tests/unified.py`: all 15 packages built and passed the export,
  selection, bootstrap, installation, version and runtime checks. The
  independent split/direct/native provider suite is `python3 tests/libraries.py`.
- A Nix package build from a source snapshot passed. Its wrapped CLI
  registered `examples/workspace.nk` with an initially empty `PATH`.

## Follow-up: monadic blocks and scoped dictionaries

The [block grammar](language.md#monadic-bindings) now distinguishes local
values from continuation parameters. Both lower to ordinary applications.
The [checked Monad family](../crates/verify/src/monad.nk) specializes methods
before constructing small records. `?{Monad m}` uses the same notation as
proof requirements, but resolves to a computational argument through scoped
dictionary search. No kernel rule, primitive layout,
native opcode or realization boundary changed.

- [Std.Monad](../Std/Monad.nk) shares one traversal across Build, Maybe and
  [user-defined State](../examples/monads/State.nk). [Equal](../examples/monads/Equal.nk)
  exercises nested prerequisites and local selection independently of Monad.
- `make verify` passed with 325 workspace tests and 8,083 Rust/Lean cases.
  `make compiler-equivalence` passed 19 Build tests with caching disabled,
  including native execution of a scoped method and State traversal after a
  named-output read. `make native-independence` passed separately.
- `make test-dynamic` passed with the Nix 2.36.1 client and a private store,
  including ABC and AC module discovery and nested continuations. The catalog
  retained its 31-node graph. Both `tests/unified.py` and `tests/libraries.py`
  passed, including all 15 installed products and split/direct/native zlib.

## Named composition and offline review

The initial focused staging, composition and review gates covered 25 tests.
Subsequent regression gates cover frozen source closures, named composition,
semantic diffs, dependency explanations and independent provider projects.
The catalog still has 15 packages and 31 producers. The nine-producer
public downstream client retains its construction; three independent projects
now also exchange native producers, selected outputs and direct stores.

The project tests build and run a C executable that checks the PNG and zlib
header versions against both shared libraries. The Nix derivation graph
confirms the exact `dev` and `out` selections, and runtime references exclude
the external development output. Symbolic checks stay separate from these
explicit registration and realization gates.

The 2,048-layer review fixture records deterministic `diff --all`, `why` and
reverse-dependency behavior. In the debug CLI, producer alias indexing and
shared path prefixes reduced peak memory from 279 MiB to 50 MiB for the deep
diff; the 2,048-consumer detailed diff went from 3.91 s to 2.20 s. Reports
matched byte for byte before and after. Reproduce locally with
`make bench-review`; these timings depend on machine and build profile.

## Remaining verification gates

The focused offline gates and provisioned catalog/project tests described in
[BUILD.md](../BUILD.md#verification) passed for this checkpoint. Full `make
test`, formal/kernel verification, dynamic RPC tests and whole-repository
provisioning have not been run here. The P9–P12 project work and measured
review optimizations are recorded in this working tree and remain uncommitted.

## Reproducible local projects

`freeze` records the checked source closure and resolved import edges separately
from the typed object binding digest. `--frozen` compares the same buffers used
for reduced replay, before construction evaluation. The snapshot is evidence,
not a source distribution mechanism or a producer identity.

The [offline experiments](../crates/cli/tests/frozen.rs) distinguish three cases:

- Moving the project and mapped root preserves the snapshot byte for byte.
- Changing an unused definition in an imported file invalidates the snapshot
  without changing selected constructions.
- Swapping two physical library locations can keep the named module bytes
  identical but change a relative import and the evaluated result from 1 to 2.
  Comparing resolved import targets catches that change.

Two explicitly named library versions can use private sibling modules and a
shared contract. The [one-module catalog client](../examples/downstream/public.nk)
retains the original nine-producer construction. No package syntax or change
of trusted rules was required.
