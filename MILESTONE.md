# Unified Build and native execution — implementation record

Baseline: `bde1af5`. `make test` passed Rust and integration tests and the
workspace interchange checks; the final ctypes load failed with 32-bit Python.
`bash tests/objects.sh` passed with x86-64 Python. Local Nix: 2.35.6.

The previous API returned inert `Step` fragments, so a bind discarding the
fragment lost the effect. The approved library break replaces these with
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
  See [the ABI](BUILD.md#continuation-abi-v1). The 14-test Build corpus ran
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
