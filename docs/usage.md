# Using the Naktam CLI

Unless noted otherwise, run these commands from the repository root with
`naktam` on `PATH`.
See the [installation instructions](../README.md#get-started) for setup. If you're
new to the language, [write your first program](tutorial.md) before trying
these examples.

## Write a construction

Return one `Build (Ref a)` computation for a single output:

```haskell
!{ source : Ref Text = "source" }
main = store {
  text <- load source;
  pure "source: ${text}"
}
```

Save this as `main.nk` in an empty directory. From there, try
`naktam inspect main.nk source=store:/nix/store/example`. The path is a
symbolic input; inspection doesn't need the file to exist.

The CLI names the result `default`. `store` gives the labelled text its own
identity. To forward the source unchanged, write `main = pure source`.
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

`M.compile` produces a program. `main` returns `M.publish "hello" hello`
directly, so the CLI names the single executable export `default`.
`naktam inspect examples/native.nk` shows the producer. With Nix,
`naktam build examples/native.nk` realizes the same ELF in the store.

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

Paths can also name a function's domain, result or lambda body, an application
argument (numbered from one, including inferred arguments), or an equality
endpoint. When a record **value** is an argument to a type, the path follows
its fields too. For example, comparing two selections gives:

```text
Type mismatch: expected Image ({ headers = "dev", shared = "bin" }), found Image ({ headers = "dev", shared = "out" })
First difference at .argument 1.shared: expected "bin", found "out"
```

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

## Share source packages

From an empty directory, create two sibling packages. The first provides a
module and the second uses it:

```sh
naktam package init greetings
naktam package init my-project
cd my-project
naktam graph my_project:default
```

`init` converts hyphens in the directory name to underscores in the package
name and creates a starter `src/Main.nk` if one does not exist. The graph
above describes the starter program. Stay in `my-project` for the next steps.

Create `../greetings/src/Greeting.nk`:

```haskell
greet : Text -> Text
greet = name => "Hello, ${name}!"

{ greet }
```

In `../greetings/naktam.toml`, replace `public = []` with
`public = ["Greeting.nk"]`. These are exact paths relative to the source
root, without a dependency alias. Modules inside the package can import
private siblings; consumers can only import the listed modules.

Append this section to **`my-project`'s** `naktam.toml`:

```toml
[dependencies]
Messages = { path = "../greetings" }
```

Replace `src/Main.nk` with:

```haskell
!{ G = "Messages/Greeting.nk" }
main = G.greet "Ada"
```

Resolve the dependency explicitly, then check and evaluate the new entry:

```sh
naktam package resolve
naktam check my_project:default
naktam eval my_project:default  # "Hello, Ada!"
```

`my_project:default` names a target in the current package. Commands that
take an entry, including `why` and both sides of `diff`, also accept a package
directory to select its default target. Without a default, a directory
selects `main.nk`.
Explicit file paths still select that file. Artifact pins come from the
entry file's sibling `naktam.lock` unless supplied explicitly.

`naktam package resolve` writes `naktam.package.lock` in the consuming package.
Commit it alongside `naktam.toml`. Checking, evaluation, graph inspection, and
the LSP consume that lock offline. The digest covers relative paths and bytes
of all dependency `.nk` files, including private and unlinked modules, not
the root project's own sources, generated locks or `naktam.sources`. Keep
symlinks outside dependency source directories. After changing a dependency's
source, public list or the set of packages, resolve explicitly. Use
`naktam package graph` to inspect the locked digests and local paths.

### Package-local imports

`[dependencies]` binds names in the package that declares them. For example,
an app can depend on two libraries:

```toml
[dependencies]
Left = { path = "../left" }
Right = { path = "../right" }
```

Both libraries can import `"Base/Api.nk"`. Each declares its own `Base`,
which can point to a different checkout or Git commit. Neither binding is
available to the app. If the app also needs `Base`, declare it in the app.
Without a declared prefix, `"Base/Api.nk"` remains a relative import. An
app dependency cannot silently replace a library's relative module.

Two paths to the same canonical package directory (including the same cached
Git commit) share one module and one set of types, even under different
aliases. Two separate checkouts are distinct, even if their files have the
same contents. For example, a constructor of `Left`'s `Base.Token` cannot
stand in for `Right`'s `Base.Token` unless both use the same declaration.

Version 2 of `naktam.package.lock` records each package's alias-to-instance
mapping. `Left:Base` in the lock or a source snapshot is a diagnostic name,
not new import syntax. A shared instance takes its shortest route from the
app, breaking ties by alias order. Changing which instance a library uses
requires explicit resolution even if no `.nk` file changed.

**Migrating:** existing version 1 locks retain flat lookup and the original
whole-directory digest until `naktam package resolve` or `update`. Declare
any dependencies previously used only through another package before
upgrading. Review the new lock and recheck frozen snapshots; a transitive
module may acquire a different logical name. This is independent of the
version of the artifact manifest `naktam.lock`.

### Pin a Git dependency

Git dependencies use an HTTPS URL and a full lowercase commit ID:

```toml
[dependencies]
Lib = { git = "https://example.org/team/lib.git", rev = "<40 hex digits>" }
```

`naktam package update` refreshes the resolved graph. `naktam sync` remains an
alias for package resolution. Fetching is never performed by checking or
editor loading. The existing `naktam.lock` file remains the construction
artifact manifest; it is separate from `naktam.package.lock`.

## Use a local source library

For a quick experiment outside a package, use `--library NAME=DIR` to
map an import prefix directly to a source directory. From `my-project` in
the [package example](#share-source-packages), copy the client outside both
packages and run it without a package lock:

```sh
cd ..
cp my-project/src/Main.nk client.nk
naktam check --reduced client.nk --library Messages=greetings/src
naktam eval client.nk --library Messages=greetings/src  # "Hello, Ada!"
```

The client still imports `"Messages/Greeting.nk"`. Without the flag, that
path would be relative to `client.nk`. With the flag, it resolves to
`greetings/src/Greeting.nk`.

- Relative directories on the command line start at the working directory.
  Repeat the flag for disjoint libraries. Names are single module components;
  `Std` is reserved. Missing directories, duplicate names and overlapping
  library roots are errors.
- A configured prefix applies throughout the import graph and takes priority
  over a local directory of the same name. There is no fallback if a module
  is missing. `"Messages.nk"` still names a sibling. Inside `Greeting.nk`,
  `"Format.nk"` would name its own sibling.
- The flag supplies source files, not construction inputs. It neither changes
  `naktam.lock` nor downloads, pins or executes dependencies. All imported
  declarations are checked, including private and unused ones. See
  [source snapshots](#freeze-a-project) to detect checkout changes.

For `naktam-lsp`, send the same names with **absolute directory paths**
in the client's initialization parameters:

```json
{"initializationOptions":{"libraries":{"Messages":"/work/greetings/src"}}}
```

Open dependency buffers take priority over disk. Use
`workspace/didChangeWatchedFiles` to notify the server about external edits.

## Freeze a project

`naktam freeze [FILE]` checks a project and atomically writes `naktam.sources`
beside the entry on success. `--frozen` verifies that snapshot **in the same
command** that checks, compares, evaluates, registers or builds the project.
It does not fetch anything or make a copy of the sources. Supply the checkouts
and object manifest as usual. Ordinary commands ignore snapshots by default.

```sh
# From the repository root; no store or network needed.
naktam freeze examples/downstream/public.nk --library Packages=pkgs --inputs pkgs/naktam.lock
naktam graph examples/downstream/public.nk --library Packages=pkgs --inputs pkgs/naktam.lock --frozen

# Separate snapshots for two entries sharing a directory.
naktam freeze examples/downstream/main.nk --library Packages=pkgs --inputs pkgs/naktam.lock --output direct.sources
naktam diff examples/downstream/main.nk examples/downstream/public.nk \
  --library Packages=pkgs --inputs pkgs/naktam.lock --left-frozen=direct.sources --right-frozen
```

`--frozen=FILE` uses an explicit snapshot instead of the sibling file. On
`diff`, `--frozen` checks both sides against their own siblings. Use the
side-specific flags instead to verify only one project or use different files.
`why` also accepts `--frozen[=FILE]`. A mismatch stops the command before
evaluation, report output, registration or realization. Failed replay never
replaces a good snapshot. A matching snapshot never skips reduced replay.

Version 1 records four distinct pieces of information:

- **Entry and sources.** Each linked module appears once, under `project/`,
  `library/NAME/` or `Std/`. SHA-256 covers the exact UTF-8 bytes, including
  comments. The ordered `imports` list records the actual targets selected
  by the linker. Moving the checkouts is fine; redirecting an import is not.
  A file outside the import closure isn't included.
- **Checker.** The CLI package version and reduced replay mode identify a
  compatibility boundary, not an exact compiler binary. Pin the toolchain
  separately to reproduce a particular compiler build.
- **Bindings.** `inputs_sha256` covers the sorted bindings for present imports, including
  unused imports and recursive output selections. Unimported lock entries
  and the order of lock lines do not affect the digest.
  A symbolic key is still symbolic. This digest cannot replace `naktam.lock`.
- **Format version.** Unknown versions and duplicate modules are rejected.

The snapshot doesn't supply import paths or authorize code. Keep the approved
file independently of an untrusted candidate and use `--frozen=FILE` when
reviewing it. Hashes are taken from the linked buffers, not a second read of
the checkout. A source edit can change the snapshot while leaving the
construction unchanged. Neither the snapshot nor its location is an input
to any derivation. A successful check makes no claim about store availability
or realized bytes.

Two library versions can coexist under distinct prefixes, for example
`--library Old=../v1 --library New=../v2 --library Contract=../common`.
Both can use sibling `Private.nk` files and explicitly import the shared
`Contract/Api.nk`. The prefix map remains global: it does not solve versions
or give different meanings to the same prefix in different libraries.

## Compare two constructions

`naktam diff LEFT RIGHT` checks two entries independently and compares the
constructions reachable from their exports. A directory means `main.nk`.
Each side uses its own sibling `naktam.lock` unless overridden. It needs
source files and manifests, **not** Git, Nix, or the pinned artifacts.

```sh
naktam diff pkgs pkgs/local.nk
naktam diff pkgs/main.nk pkgs/shared.nk --json

# Same client and pins, two checkouts of the package library
naktam diff examples/downstream examples/downstream --inputs pkgs/naktam.lock \
  --left-library Packages=pkgs --right-library Packages=../other/pkgs

# Same sources, two sets of pins
naktam diff examples/downstream examples/downstream --library Packages=pkgs \
  --left-inputs pkgs/naktam.lock --right-inputs ../other/pkgs/naktam.lock
```

`--library` and `--inputs` apply to both sides. Use the side-specific
forms *instead* for a given prefix or manifest. A comparison exits successfully
whether or not the constructions differ. Invalid inputs or a failed check
stop the comparison without emitting a partial report.

### Reading the report

The local example redirects one use of zlib; the shared example changes
the producer itself. Here are the relevant lines of the latter:

```text
  libdeflate: transitively affected → zlib (workspace[4].args[2]: "-O3" → "-O2")
  libpng: transitively affected → zlib (workspace[4].args[2]: "-O3" → "-O2")
  zlib: directly changed (workspace[4].args[2]: "-O3" → "-O2")
```

`--json` renders the same report:

- `inputs` lists changed, added or removed artifact imports, even unused
  ones. Bindings that neither program imports do not appear.
  Replay sees only symbolic input shapes. Comparison then binds references
  to the supplied identities, including recursive output selectors.
- `exports` maps names to `status`: `added`, `removed`, `directly_changed`,
  `transitively_affected`, `unchanged` or `unresolved`. A direct change can
  be a local recipe edit, a different selection or a redirect to another
  producer while the original remains exported. A transitive change has a
  `path` from the export through dependencies to one cause. `difference`
  gives a representative `field`, `before` and `after`, not an exhaustive
  patch. Positions are zero-based. Literal text is shown quoted to distinguish
  it from references.
- `sharing` reports splits and merges of structurally identical producer
  occurrences at matching positions, separately from recipe changes.
- If either export collection depends on a read, `deferred` compares the
  known read `frontier` and `generator`, including captures and worker code.
  `deferred.exports` is `unresolved` even when both generators match. Names
  known on only the static side are **not** presumed added or removed.

The comparison includes ordered commands, environment, platform, outputs,
fixed-output hashes, persistence and executable descriptions. It ignores
source locations, diagnostic groups and graph numbering. It never infers
an edge from a string that looks like a store path. `unchanged` means the
known construction matches, not a proof of program equivalence, identical
Nix paths, store availability or runtime closure. For example, a dependency
used only by tests can still affect a build.

### Review every known edit

A summary can show `-O3` → `-O2` both when that is the only edit and when
the same recipe also changes `-static-libgcc` → `-shared-libgcc`. Use
`--all` to see both. Text groups identical edits within a producer and
shows one field plus the count of other sites. Use JSON for every site:

```sh
naktam diff pkgs pkgs/local.nk --all
naktam diff pkgs pkgs/local.nk --all --json
```

`--all --json` keeps the summary and adds `details`:

- Start at `details.exports[NAME]` for each changed export. For a deferred
  comparison, start at `details.frontier` and `details.generator` instead;
  `details.exports` stays empty. Do not infer equality of future exports.
- Each edit gives `field`, zero-based `occurrence`, `before` and `after`.
  An occurrence counts parts of the same field (including literal chunks),
  or the position in the ordered read frontier. `null` means absent. Atoms
  distinguish a `literal`, a recipe `value` and a typed `reference`. The
  latter carries a kind including any selector, a display label, and either
  an input key or a structural producer digest. Digests are comparison
  identities, **not** Nix store paths. The text report abbreviates them.
- Follow an optional `cause` to `details.producers[cause].changes`. Visit
  each index once: many sites, branches or exports can refer to the same
  pair. Indices are local to this report. Compare the producer identities,
  not just names: different variants can have identical names. A new alias
  does not add the existing recipe again. A new unmatched recipe lists its
  fields against `null`. Also check top-level `inputs` and `sharing`.

For the local override, 90 libpng reference sites point to the same zlib
comparison. It has 30 flag edits, including both workspace operations and
lowered arguments. These counts are not counts of separate compilations.
The [example scope checker](../tests/review_scope.py) permits only this
redirect and the optimization change, rejecting changed inputs, sharing or
unresolved results. Run the checker, CLI and baseline from a trusted checkout:

```sh
cargo build --locked -p naktam-cli
python3 tests/review_scope.py pkgs/local.nk   # accepts
python3 tests/review_scope.py pkgs/shared.nk  # rejects
```

This checks a construction change, not the source tree. An unused source edit
can be invisible. Review the source separately and keep the candidate fixed
between review and use.

## Explain a dependency

Use `naktam why FILE EXPORT DEP` to follow references in one checked
construction. Like `diff`, it accepts a project directory, `--inputs` and
`--library`. It does not query the store or run a build.

```sh
naktam why pkgs/local.nk libpng zlib-custom
naktam why pkgs/local.nk libpng zlib
naktam why pkgs/local.nk libdeflate zlib
naktam why pkgs libpng input:compiler --all --json
```

The first two queries distinguish two producers with the same package name
and version:

```text
libpng → zlib-custom: direct construction dependency
    zlib-custom: Drv^out at workspace[4].args[3] (run gcc) "-I<ref>/include"
    89 more reference sites (use --all)
libpng → zlib: no known construction path
```

`DEP` can be an export, an input (`input:KEY`) or an internal producer
(`node:N` for `#N` in `inspect` **on this graph only**). A bare name tries
exports before inputs; `export:NAME` forces an export lookup. Asking about a
whole `Drv` matches references to it or its outputs. Asking about an exported
selection matches only that output. Two exports of the same object are
aliases, not a dependency chain.

By default the report shows one shortest path and an example site for each
reference kind on each step. `--all` lists every known producer path and all
sites. Repeated references, including a workspace argument and its lowered
builder argument, count as sites on one edge, not separate paths. Positions
are zero-based; `<ref>` marks the reference between neighboring literals.

`--json` includes all `uses` on each reported step, even without `--all`.
`status` is `direct`, `transitive`, `same_object`, `no_path` or `unresolved`.
`paths` contains steps starting **after** the named export. If exports are
still unknown, the status stays `unresolved`; any `generator_paths` explain
only prerequisites of discovery. Unknown names on a static graph are errors,
whereas `no_path` is a successful query between known endpoints. The report
explains construction dependencies, not runtime propagation or inferred roles.

### Find dependent exports

```sh
naktam why pkgs --dependents zlib
naktam why pkgs/local.nk --dependents zlib-custom --json
```

The first finds `libpng` and `libdeflate`; the second finds only `libpng`.
This query lists direct and transitive dependents, not aliases of the target.
A direct use takes precedence over an additional indirect path. The JSON
`unresolved` flag distinguishes unknown exports from an empty result. Use the
two-endpoint `why` form for paths and reference sites.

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

## Import a Nix package

Use the existing reference types in your entry file. The quoted source is
both the acquisition request and the manifest key. For example:

```haskell
!{ O = "Std/Object.nk",
   compiler : O.ProducerRef = "nix:nixpkgs#stdenv.cc",
   headers : O.StoreRef = "nix:nixpkgs#zlib^dev",
   runtime : O.StoreRef = "nix:nixpkgs#zlib^out" }
main = pure { default = headers, runtime, compiler }
```

```sh
naktam check                # no Nix or lock required for these inputs
naktam inspect
naktam lock                 # creates or extends the sibling naktam.lock
naktam build                # selects headers; link: result-dev
naktam build --output runtime
```

See [the greeting example](../examples/external/main.nk) for a new derivation
built on top of two imported producers. `naktam lock examples/external` also
works from the repository root; pass a file, directory or package target.

- `nix:FLAKE#ATTR` imports a producer, not a recipe. `^NAME` selects one
  output, retaining the producer dependency. A local flake like
  `nix:../tools#compiler` is relative to the entry directory. Registry names
  and refs like `nix:github:NixOS/nixpkgs/nixos-unstable#hello` work too.
  The existing import-key restrictions apply (in particular, no `=`).
- `drv:/nix/store/…-foo.drv`, `drv:/nix/store/…-foo.drv^dev` and
  `store:/nix/store/…-data` can be used directly as quoted sources. They
  already specify concrete identities and don't need a lock or flakes.
- `check`, `inspect`, `graph` and the editor infer the input shape without
  running Nix. `build`, `add`, `freeze` and `--frozen` require concrete
  bindings. Changing a source string cannot reuse the old key. Explicit
  `KEY=OBJECT` or `--inputs` overrides replace **all** bindings; they may
  use the local import names instead of source keys.

With `nix-command` and `flakes` enabled, `lock` checks the program, resolves
each flake once, evaluates derivation paths with import-from-derivation
disabled, and validates the requested outputs before atomically writing.
The v4 lock adds a JSON map of source keys to pinned flake URLs above the
ordinary object lines. Re-running `lock` uses those URLs and rejects changed
identities. Use `naktam lock --update` to refresh the entry's flakes.
Unrelated bindings are preserved, since siblings can share a lock. Ordinary
keys in a mixed project must already be bound. As with other manifests,
pins are not GC roots; a URL pointing at a local path may need provisioning
on another machine. Build and registration never resolve flakes implicitly.

## Pin a project's inputs

Declare each external dependency in the import map. For example,
`!{ Object = "Std/Object.nk", compiler : Object.ProducerRef = "compiler", source : Ref Text = "source" }` binds
just those two identities in `main`. `main = pure { compiler, source }`
forwards both without reading a file or creating a producer. `Object.ProducerRef` identifies
a producer (unlike the `Std.Build.Drv` recipe record). `Object.StoreRef` identifies a
direct artifact or a selected output. Text cannot create either identity.
The quoted key selects the lock entry, not the local name. A program with
no artifact imports receives no bindings, even with a nonempty lock.

An [optional artifact import](language.md#artifact-imports) such as
`manual : Maybe (Ref Text) = "docs"` yields `Nothing` if `docs` is absent
and `Just` the reference for a direct artifact or selected output. A whole
producer is an error, not a missing key. Adding or removing `docs` changes
frozen bindings; adding an undeclared key does not.

Use `naktam lock KEY=OBJECT ...` with the **complete** set of manual bindings.
This form replaces the lock rather than discovering sources. Local acquisition must
be explicit, for example `nix store add ./source.txt`. These are the v2 forms
(paths abbreviated):

```text
# naktam.lock v2
compiler=drv:/nix/store/…-gcc.drv
headers=drv:/nix/store/…-zlib.drv^dev
source=store:/nix/store/…-source.txt
```

The CLI labels the whole producer `Drv` and the two artifacts `Store`.
Even a `.drv` **file used as data** is `store:`, not `drv:`.
Repeated selectors such as `drv:/nix/store/…-generator.drv.drv^out^dev`
use a v3 manifest. Only the final selector describes the artifact. See
[dynamic exports](../BUILD.md#dynamic-exports-and-selectors) for the distinction
between registering a selector and realizing a manifest of original identities.
`naktam lock` validates the available roots and their selections, then atomically replaces
`naktam.lock`. Bare `KEY=/nix/store/….drv` arguments and v1 locks remain
valid derivation inputs. Pure commands use names and kinds, not store contents.

- With no filename the CLI uses the package's default target, or `main.nk`
  if there isn't one. It looks for `naktam.lock` **beside the entry**, not
  in parent directories. [Source imports](#import-a-nix-package) can supply
  symbolic input shapes even without a lock.
- Explicit inputs replace the entire sibling lock for one invocation. For
  example, `naktam check examples/main.nk bash hello` only needs names for
  the two producers. `--inputs FILE` instead loads a required manifest; it
  does not merge bindings.
- **Manifests identify objects, not their availability.** They are not GC roots. Another machine needs the store objects, derivation closures or appropriate substitutes.

## From a program to a build

Here is a project with a provisioned Bash derivation and an immutable file.
The first project need not build its outputs before sharing them:

```haskell
-- project-a/main.nk
!{ Object = "Std/Object.nk", B = "Std/Build.nk", bash : Object.ProducerRef = "bash", source : Ref Text = "source" }
main = {
  spec = B.bash bash "x86_64-linux" "example" "echo body > $out; echo header > $dev";
  lib = B.allocate evidence (B.withOutputs ["out", "dev"] spec);
  pure { library = lib, headers = output lib "dev", source }
}
```

```haskell
-- project-b/main.nk
!{ headers : Ref Text = "headers", source : Ref Text = "source" }
main = pure { default = headers, source }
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

`output : Object.ProducerRef -> Text -> Object.Store` preserves producer identity without guessing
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
reference from a record of explicitly imported artifacts. This uses the same `--manifest` and `--inputs`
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


## Measure review scalability

`tests/review_scale.py` builds deterministic deep diamond and wide fan-out
fixtures without the store. It checks report determinism, producer comparison
counts, sharing and reverse dependency results while printing median time and
JSON size. Run a small correctness pass with `make test-review`; use
`make bench-review` for three 2,048-node measurements. These times are
machine- and build-profile-dependent.
