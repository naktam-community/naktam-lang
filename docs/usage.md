# Using the Naktam CLI

Run these commands from the repository root with `naktam` on `PATH`.
See the [installation instructions](../README.md#get-started) for setup.

## Write a construction

Start with a function such as `label = s => "source: ${s}"`. Given an
immutable input `p.source`, `bind (readText p.source) (s => pure (label s))`
describes how to obtain the labelled text. `store` gives that result its
own identity. Pass `refStore r` to a consumer without reading the file.
See [a complete project](../examples/persist.nk) and the [authoring guide](../BUILD.md#authoring-a-construction)
for scoped files, structured commands and persistent software products.

The [static module example](../examples/modules/static.nk) and [runtime version](../examples/modules/main.nk)
use the same checked [compile and link functions](../examples/modules/Modules.nk).
Try `naktam graph examples/modules/static.nk cc=store:/nix/store/cc sources=store:/nix/store/src`
with symbolic inputs. [The unified catalog](../pkgs/main.nk) applies the
same Build model to all 15 packages, including zlib and its consumers.

## Compile a standalone executable

On Linux x86-64, [examples/native.nk](../examples/native.nk) prints a greeting using a native write to stdout. It needs no Nix store, external assembler, linker, system headers or C/C++ compiler:

```sh
naktam native examples/native.nk --output ./hello-native
./hello-native   # Hello, Naktam!
```

The example uses `main : Objects -> Build Objects`. `M.compile` produces a
program; `M.publish` describes an immutable executable and `B.exportRef`
exports its producer as `default`. `naktam inspect examples/native.nk` shows
the producer. With Nix, `naktam build examples/native.nk` realizes the same
ELF in the store.

`native` extracts the closed `default` image without Nix, writes it atomically
and prints its literal launch arguments as JSON (`[]` here). It does **not**
run the result. Raw `Std.Machine.Program` values and pure builds of them
remain supported. Use `build` for other derivations or deferred outputs.
Only execute trusted programs: standalone binaries run with your permissions,
outside the Nix sandbox.

## Read a checker error

`naktam check FILE` and the language server share the same diagnostic
summary. A type mismatch keeps the aliases available at the failing
expression. For example, two records that differ in a nested field report:

```text
Type mismatch: expected Want, found Got
First difference at .z.item: expected Bool, found Nat
```

Paths can also name a function's domain or result, an application argument
(numbered from one, including inferred arguments), or an equality endpoint.
The first difference is a guide to comparing the reduced types, not a
proof of inequality. Short expansions may appear below the summary. If a
further normalization pass makes progress, a reduction-limit note warns
that the first pass did not finish. That diagnostic pass cannot make an
otherwise failing program pass.

For an unresolved `@{...}` parameter, look for the binder name and type
next to its `?` number. A missing dictionary can list visible candidates
and the argument or prerequisite that prevented selection.

Each default CLI diagnostic is at most 8 KiB, including the location,
source excerpt and caret. Multiple errors are reported separately. Long
lines are cropped around the original span; editor ranges are unchanged.
To see expanded types, uncropped source and all recorded candidate
failures, put `--verbose` before the file name:

```sh
naktam check --verbose FILE
naktam check --reduced --verbose FILE
```

Both commands run the same reduced replay and remain silent on success.

## Use a local source library

A nested path like `"Algebra/Double.nk"` is relative to the importing file.
To use a separate checkout, assign a directory to a prefix with
`--library NAME=DIR`. For example, with `naktam-mathlib` beside this
repository, the [example client](../tests/m9/Client.nk) imports
`"Mathlib/GroupTheory.nk"` without copying files:

```sh
naktam check --reduced tests/m9/Client.nk --library Mathlib=../naktam-mathlib
naktam eval tests/m9/Client.nk --library Mathlib=../naktam-mathlib  # True
```

- Relative directories on the command line start at the working directory.
  Repeat the flag for disjoint libraries. Names are single module components;
  `Std` is reserved. Missing directories, duplicate names and overlapping
  library roots are errors.
- A configured prefix applies throughout the import graph and takes priority
  over a local directory of the same name. There is no fallback if a module
  is missing. `"Mathlib.nk"` still names a sibling. Inside `GroupTheory.nk`,
  `"Logic.nk"` still names its own sibling.
- The flag supplies source files, not construction inputs. It neither changes
  `naktam.lock` nor downloads, pins or executes dependencies. Pin the checkout
  separately if reproducibility matters. All imported declarations are checked,
  including private and unused ones.

For `naktam-lsp`, send the same names with **absolute directory paths**
in the client's initialization parameters:

```json
{"initializationOptions":{"libraries":{"Mathlib":"/work/naktam-mathlib"}}}
```

Open dependency buffers take priority over disk. Use
`workspace/didChangeWatchedFiles` to notify the server about external edits.

## Build the pinned examples

The [greeting project](../examples/main.nk) uses Bash and GNU Hello. The
[example lock](../examples/naktam.lock) identifies both derivations. Checking
and inspection need only their identities; building needs the derivations
available in the store. With flake-enabled Nix, `nix develop .#demo` provides
the CLI and evaluates the pinned derivation paths for the demo.

```sh
cd examples
naktam check              # silent on success
naktam graph              # symbolic JSON, no store access
naktam inspect            # readable dependencies from the same graph
naktam build
cat result                # Hello, world!
naktam build --output greeting
cd ..
```

## Pin a project's inputs

`main = inputs => inputs` forwards the exact objects it receives, with no
new graph nodes. `Drv` describes a construction; `Store` refers to an immutable
artifact, either a direct store object or a producer's selected output.
Derivation-only inputs retain `Packages keys`. Mixed inputs use a record
with the actual field types. Text cannot create either kind of reference.

Use `naktam lock` with the **complete** set of bindings. Local acquisition must
be explicit, for example `nix store add ./source.txt`. These are the v2 forms
(paths abbreviated):

```text
# naktam.lock v2
compiler=drv:/nix/store/…-gcc.drv
headers=drv:/nix/store/…-zlib.drv^dev
source=store:/nix/store/…-source.txt
```

The `drv:` form without a selection denotes a `Drv`; the other two bindings
are `Store`. Even a `.drv` **file used as data** is `store:`, not `drv:`.
Repeated selectors such as `drv:/nix/store/…-generator.drv.drv^out^dev`
use a v3 manifest. Only the final selector describes the artifact. See
[dynamic exports](../BUILD.md#dynamic-exports-and-selectors) for the distinction
between registering a selector and realizing a manifest of original identities.
`naktam lock` validates the available roots and their selections, then atomically replaces
`naktam.lock`. Bare `KEY=/nix/store/….drv` arguments and v1 locks remain
valid derivation inputs. Pure commands use names and kinds, not store contents.

- With no filename the entry is `main.nk`. The lock is **beside the entry**, not in parent directories. A missing sibling lock means no inputs.
- Explicit inputs replace the entire sibling lock for one invocation. For example, `naktam check examples/main.nk bash hello` only needs names for `Drv` fields. `--inputs FILE` instead loads a required manifest; it does not merge bindings.
- **Manifests identify objects, not their availability.** They are not GC roots. Another machine needs the store objects, derivation closures or appropriate substitutes.

## From a program to a build

Here is a project with a provisioned Bash derivation and an immutable file.
The first project need not build its outputs before sharing them:

```haskell
-- project-a/main.nk
!{ B = "Std/Build.nk" }
main = inputs => {
  spec = B.bash inputs.bash "x86_64-linux" "example" "echo body > $out; echo header > $dev";
  lib = drv (B.withOutputs ["out", "dev"] spec);
  { library = lib, headers = output lib "dev", source = inputs.source }
}
```

```haskell
-- project-b/main.nk
main = inputs => { default = inputs.headers, source = inputs.source }
```

```sh
naktam add project-a/main.nk --manifest objects.lock
naktam inspect project-b/main.nk --inputs objects.lock
naktam build project-b/main.nk --inputs objects.lock
naktam build project-b/main.nk --inputs objects.lock --output source
```

`add` registers reachable derivations without realizing them. It prints JSON
(bare paths for `Drv`, tagged strings for `Store`) and optionally writes a
sorted, atomically replaced manifest. Project B needs neither A's code nor
its evaluator. `--output` chooses an **export**. A derivation export builds
`out`; a selected artifact builds its named output; a direct artifact is
linked unchanged. The CLI prints the concrete path. Nix names the link
`result` for `out` and direct artifacts, or e.g. `result-dev` for `dev`.

`output : Drv -> Text -> Store` preserves producer identity without guessing
paths. Use `d.out` for the original contextual **text** convenience, or
`output d "out"` to export the artifact itself. `s.path` renders a `Store`
as contextual text; interpolation and arguments expecting `Text` also render
it. `Path.artifact s` constructs a typed store path. Direct references become
source dependencies, while selected outputs become deduplicated requirements
on their producer. Literal path strings carry no dependency. `graph` checks
local selections; validating an external selection requires an explicit store
command. The legacy `emit` command is restricted to default-output derivation
graphs; use manifests for interchange.

For [typed interchange](../BUILD.md#sharing-a-typed-interface-between-projects),
both projects can import one checked module declaring `Std.Interface` fields.
The producer exports a typed reference and the consumer gets the matching
reference from its input record. This uses the same `--manifest` and `--inputs`
commands. A lock carries identities, not executable code or type declarations.

`build` checks the whole program, including unused recipes, then evaluates the requested export (`default` if omitted). It shares the results of top-level definitions, lambda arguments, local bindings and record fields on first use. Lists and constructor arguments are still eager. When the checked result type doesn't establish that a sibling export is an object, the evaluator checks its value too. For static results, `graph`, `emit` and unselected `add` evaluate the full collection; use `graph` to catch runtime errors or invalid derivation attributes in recipes you aren't building.

Useful commands from the repository root:

```sh
naktam std                                # list bundled modules
naktam std Std.List                       # print the bundled Naktam source
naktam eval tests/stdlib.nk               # lists, vectors, records and proofs
naktam types tests/tree.nk                # includes foldTree, recTree and inductTree
naktam graph examples/modular.nk           # inspect the graph as JSON
naktam add examples/main.nk                # register only; print .drv paths as JSON
naktam build examples/modular.nk --output modular
```

For deferred exports, `naktam inspect` also explains [which computations get
independent workers](computation.md#inspect-the-persistence-decisions) and why
others keep ordinary checked persistence. No store access is needed.

## Native workspaces

Use `B.workspace env name kind (w => ...)` to group `Build` effects. A write
followed by a process uses `B.then (F.writeText w file contents) (Cmd.execute w cmd [])`.
`Cmd.capture` returns ordinary bytes for the continuation. See the
[workspace example](../examples/workspace.nk) and [authoring guide](../BUILD.md#authoring-a-construction).

```sh
naktam inspect examples/workspace.nk
naktam build examples/workspace.nk
cat result/greeting.txt
```

The [native compiler](../BUILD.md#native-execution) directly lowers checked
closures, operations and captured environments to Cranelift. Its internal
linker combines application code with a runtime built once with Naktam.
Registration does not invoke an external compiler, linker or `ldd`.
Ordinary constructions do not need the [low-level word interface](internals.md#low-level-machine-code).
