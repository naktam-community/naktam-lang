# Naktam

Naktam is a pure, dependently typed language for computation with explicit
persistence. Compose functions over immutable inputs and choose which
results deserve their own identities. You can check types and inspect
dependencies without a Nix store, then ask Nix to realize an output.

**Already use Nix?** [Which packages change if I override zlib?](docs/from-nix-to-naktam.md)
Translate a derivation, catch a missing `dev` output and trace a dependency
change through a package set, all before building.

**New to the language?** [Write your first program](docs/tutorial.md).
Start with `main = 2 + 3 * 4`, write a function, then use it to describe a
build. Both tutorials work without a Nix store.

**Writing a configuration library?** [Checked record defaults](docs/language.md#checked-record-defaults)
shows how to accept partial records, require specific fields and override
platform defaults without placeholder store references.

## Get started

The native backend targets **Linux x86-64**. From the repository root,
choose one way to put `naktam` on your `PATH`:

- **Nix** with `nix-command` and `flakes` enabled: run `nix shell .`.
- **Cargo** with the `x86_64-unknown-linux-gnu` Rust target, a system linker
  and static glibc: run the commands below. If `libc.a` is outside the
  linker search path, set `NK_STATIC` to its directory before building.

```sh
cargo build --locked -p naktam-cli
export PATH="$PWD/target/debug:$PATH"
```

### Try it without a store

[The native example](examples/native.nk) exports an executable through the
construction interface. These commands need no Nix installation
once you have the CLI:

```sh
naktam check examples/native.nk
naktam inspect examples/native.nk
naktam native examples/native.nk --output ./hello-native
./hello-native  # Hello, Naktam!
```

`native` writes the closed executable and prints its launch arguments as
JSON. It does not run it. Only run binaries you trust; they execute outside
the Nix sandbox.

### Build with Nix

```sh
naktam build examples/native.nk
./result  # Hello, Naktam!
```

`build` realizes the same executable in the store and links it as `result`.
Only `lock`, `inputs --refresh`, `sync --locked`, `sync --offline`, `add` and `build` invoke Nix.
The flake package supplies the Nix CLI; a Cargo build needs `nix` and
`nix-store` on `PATH` with `nix-command` enabled and
support for derivation JSON v4. Registration and builds use the store directly.
Flake evaluation requires `flakes` and is limited to `lock`, `sync --locked`
and explicit name discovery with `inputs --refresh`.

**Publishing to Nix users?** [Export a package flake](docs/usage.md#export-a-package-flake)
from a checked static construction. The consumer can use `nix build`, `nix run`
or `environment.systemPackages` without installing Naktam or importing a module.

## Explore projects

To keep provider URLs out of program text, declare a [named input](docs/usage.md#name-an-input-provider)
in `naktam.toml`. With `output = "out"` as the [provider default](docs/usage.md#set-provider-defaults),
import it once and use the members you need:

```haskell
!{ tools = "input:tools" }
main = pure { default = tools.hello, shell = tools.bash }
```

Run `naktam graph examples/providers` to try [this example](examples/providers/src/Main.nk)
without Nix. Its [manifest](examples/providers/naktam.toml) uses `from = "producers"`
to [derive a namespace](docs/usage.md#derive-a-provider) of selected outputs.
Replace the local object manifest with a flake exporting the same producers
without changing the program.

[Browse available inputs](docs/usage.md#browse-inputs) without building the project:

```sh
naktam inputs --entry examples/providers          # producers, tools
naktam inputs tools --entry examples/providers    # bash, hello
```

In the editor, type `tools.` for offline suggestions. For flake providers,
run `naktam inputs tools --refresh` in the project to discover additional names.

Modules can [request their own inputs](docs/usage.md#request-inputs-in-a-module).
For example, let [Tools.nk](examples/providers/src/Tools.nk) select `tools.hello`
and `tools.bash`. The entry only needs the module's exports:

```haskell
!{ T = "Tools.nk" }
main = pure { default = T.greeting, shell = T.shell }
```

Try `naktam graph examples/providers/src/Modular.nk`. The entry package
chooses the provider, and modules requesting the same key share one pin.

To [use existing Nix packages](docs/usage.md#import-a-nix-package), write
`hello : O.ProducerRef = "nix:nixpkgs#hello"` in the entry import map with
`O = "Std/Object.nk"`. Try the [complete example](examples/external/main.nk):

```sh
cd examples/external
naktam inspect             # symbolic, even before locking
naktam lock                # resolve Bash and GNU Hello from nixpkgs
naktam build
cat result                 # Hello, world!
cd ../..
```

For an existing project with committed locks, use `naktam sync --locked`
to [restore missing inputs](docs/usage.md#restore-locked-inputs) before building.
Use `naktam sync --offline` to check availability without fetching anything.

The [document pipeline](docs/computation.md) shows how to edit one page and
reuse the others. [Compiling and linking C modules](examples/modules/Modules.nk)
uses the same model for software construction. The [compression projects](examples/projects/README.md)
share libpng and zlib across projects through manifests.

To explore a larger project without building it, run
`naktam inspect pkgs/tree.nk` or `naktam graph pkgs/main.nk`. The
[catalog](pkgs/main.nk) builds 15 packages from source, including `tree`,
`zlib` and `libpng`. [Compare two catalog entries](docs/usage.md#compare-two-constructions)
and [trace a dependency](docs/usage.md#explain-a-dependency) without store access:

```sh
naktam diff pkgs pkgs/local.nk
naktam diff pkgs pkgs/local.nk --all --json
naktam why pkgs/local.nk libpng zlib-custom
naktam why pkgs/local.nk --dependents zlib-custom
```

To see which dictionaries the checker selected and why, run
[`naktam explain examples/monads/Equal.nk`](docs/usage.md#explain-dictionary-choices).
It shows the chosen implementations and their prerequisites without
evaluating the program. Use [`naktam diff LEFT RIGHT --resolutions`](docs/usage.md#compare-dictionary-choices)
to compare those choices alongside changes to the build graph.

To check a project against approved sources and object bindings, use
[`naktam freeze` and `--frozen`](docs/usage.md#freeze-a-project). The
[downstream example](examples/downstream/public.nk) customizes the catalog
through one public module.

To share `.nk` files across repositories, create a package with `naktam package
init`. From the consumer, run [`naktam package add Utils --path ../utils`](docs/usage.md#share-source-packages)
or [pin a Git commit](docs/usage.md#pin-a-git-dependency). Both `package add`
and `package remove Utils` update `naktam.toml` and the source lock.
[Preview a Git upgrade](docs/usage.md#change-a-git-pin) with
`naktam package pin Utils --rev "$commit" --dry-run --check` to see which
packages would start or stop sharing declarations and verify the consumer
against the proposed sources. Omit `--dry-run` to apply only if checks pass.
When libraries must agree on a shared type, [upgrade them together](docs/usage.md#upgrade-dependencies-together)
by repeating `NAME --rev REV` in one command.
Use `naktam package resolve` after manual edits.
To [publish a local source graph](docs/usage.md#publish-a-local-source-graph),
run `naktam package publish publish.toml release`. Each entry is a Nix
out-link to its checked source closure. Use `nix copy` to transfer it and
`naktam package checkout release/filter client` to install it offline.
Only the root package is copied for editing. The checkout retains the entry
and [reads its dependencies directly from Nix](docs/usage.md#check-out-a-published-entry).
[Downstream packages](docs/usage.md#pin-a-published-source) use the exact
Nix source paths printed by `publish`. Publishing and checking out these
closures require no Git executable or repository URL.
After cloning, [run `naktam package restore`](docs/usage.md#restore-sources-after-cloning)
to fetch missing dependencies without changing the lock or needing a build
target. [Run `naktam package check`](docs/usage.md#check-a-package) to verify
the public modules and targets offline, or `naktam package check --lib` for
just the library. [Dependency names are package-local](docs/usage.md#package-local-imports):
two libraries can use different revisions of the same dependency without
renaming imports. A shared checkout links once. Use
[`naktam package why Left:Base`](docs/usage.md#trace-a-source-dependency) to
see which other imports reach that checkout and which manifests pin it.
For unpublished changes, [use a local workspace](docs/usage.md#develop-against-local-checkouts).
`naktam package check --workspace dev.toml` substitutes complete packages for
selected Git instances without rewriting the consumer's manifest or locks.
Pass `dev.toml` as [`initializationOptions.workspace`](docs/usage.md#use-a-package-workspace-in-the-editor)
to navigate and check the same local sources in `naktam-lsp`.
The separate [naktam-pkgs](../naktam-pkgs/README.md) collection is a source
package. It [bundles a subpackage](docs/usage.md#bundle-a-subpackage-with-a-git-checkout)
for typed artifact interfaces. The compiler's `pkgs/` stays self-contained
for compatibility tests.

## Documentation

| Topic | Start here |
| --- | --- |
| Tutorials | [From Nix to Naktam](docs/from-nix-to-naktam.md) · [Your first program](docs/tutorial.md) |
| Presentation guide | [From Nix to Naktam](docs/presentation.md) |
| Computation | [Values, persistence and reuse in a document pipeline](docs/computation.md) |
| CLI and examples | [Inputs, manifests, named outputs and workspaces](docs/usage.md) |
| Writing constructions | [Build, typed references, files and processes](BUILD.md) · [Recipes and identities](docs/DERIVATIONS.md) |
| Language | [Grammar, types, evidence and modules](docs/language.md) · [Standard library](docs/language.md#standard-library) |
| Editor | [Diagnostics and `naktam-lsp`](docs/language.md#diagnostics-and-editor) |
| Packages | [Bootstrap inputs, recipes and benchmarks](docs/catalog.md) |
| Parallelism | [Automatic compiler work, workspace barriers and measurements](docs/parallelism.md) |
| Implementation | [Compiler and limitations](docs/internals.md) · [Kernel audit](crates/kernel/AUDIT.md) · [Trust inventory](crates/verify/TRUST.md) · [Lean proofs](formal/README.md) |

## Development

```sh
cargo build --locked --workspace           # CLI, language server and development tasks
cargo test --locked --workspace            # Rust tests, including embedded Std
nix develop -c cargo xtask offline         # focused offline checks
nix develop -c cargo xtask test            # Rust, integration and store interchange tests
nix develop .#formal -c cargo xtask verify # also check the kernel boundary and Lean correspondence
```

Run `cargo xtask help` from the workspace root for the full task list.
The development shells supply the static runtime dependencies. Lean is
optional for normal use. See [verification](BUILD.md#verification) for the
separate dynamic and catalog suites, and the [kernel history](docs/ROADMAP.md)
for earlier design decisions.

The adapted Nixpkgs recipes retain their [upstream notice](pkgs/COPYING).

## Mathematics libraries

Reusable mathematical programming foundations are bundled in `Std`, including
setoids, respectful maps, integer and rational arithmetic, equality decisions,
and arithmetic congruence proofs. Higher-level algebra, fields, topology, and
category theory live in the separate `naktam-mathlib` repository. See the
[library boundary](docs/MATHLIB.md) for import examples. Compiler tests use
the embedded `Std` and never require a Mathlib checkout.
