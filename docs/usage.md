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

For repeated checks, put options before the files:

```sh
naktam check --timings FILE
naktam check --cache FILE
naktam check --batch --cache --library Mathlib=../naktam-mathlib First.nk Second.nk
```

`--timings` emits a JSON line on stderr. `--batch` emits one JSON result
per file on stdout and exits unsuccessfully if any check fails. An in-memory
session can reuse independently replayed, unchanged imports. `--cache` also
persists compiled elaboration proposals for use by later processes. This is
opt-in, offline, local to the user and independent of source-package locks.
It never persists kernel admissions. `check` and editor analysis validate
[exportability](CHECK-EXPORT.md) after replay without normally generating
executable code. See [session measurements](CHECK-SESSIONS.md)
and [storage, invalidation and cleanup](ARTIFACTS.md).

Both commands run the same reduced replay and remain silent on success.

## Explain dictionary choices

`naktam explain` shows which implementation the checker selected for each
[automatic dictionary request](language.md#scoped-computational-dictionaries)
and which prerequisites made it applicable. Try the same example in text and
JSON:

```sh
naktam explain examples/monads/Equal.nk
naktam explain examples/monads/Equal.nk --json
```

For example, the nested list comparison needs two instances of `listEqual`
and one `natEqual`:

```text
project/Equal.nk:28:4
  Equal (List (List Nat)) via listEqual [module] (project/Equal.nk:13:1)
    Equal (List Nat) via listEqual [module] (project/Equal.nk:13:1)
      Equal Nat via natEqual [module] (project/Equal.nk:7:1)
```

The location above the tree is the request. Each line names the goal,
selected binding, search scope and definition location when available.
The scope is `local` (including parameters), `module`, `import`, `prelude`
or `constructor` (the indexed fallback). Two calls with the same goal can
select different implementations when one has a local binding in scope.

By default, roots are requests in the entry file, including its helper
definitions. A tree always includes its selected prerequisites, even across
packages. `--all` also shows separate requests made inside imported files,
including `Std`. The report covers checking, not execution: it can include
code that never runs. Explicitly passed dictionaries, proofs and synthesized
record adapters are not searches. `?{evidence}` does request a search when
the expected type is a dictionary. Failed alternatives are not part of a
successful tree.

`--json` returns a `resolutions` array in source order. Each root has an
`at` location. Each node contains `goal`, `provider`, `scope`, `definition`
(`null` if unavailable) and `prerequisites` in parameter order. Locations use
logical source names and one-based lines and character columns. With no
searches the array is empty.

Like `check`, `explain` accepts symbolic bindings, `--inputs`, `--library`,
`--workspace` and `--frozen`. It prints a report only after successful
checking, reduced replay and any requested snapshot verification. It does
not evaluate the entry point or touch the store. Use [`package why`](#trace-a-source-dependency)
for source package routes, [`why`](#explain-a-dependency) for build graph
dependencies and [`diff --resolutions`](#compare-dictionary-choices) to
compare selections across two constructions.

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

Give the dependency a local import name in `my-project`:

```sh
naktam package add Messages --path ../greetings
```

This writes the source lock and adds the following to `naktam.toml`:

```toml
[dependencies]
Messages = { path = "../greetings" }
```

Replace `src/Main.nk` with:

```haskell
!{ G = "Messages/Greeting.nk" }
main = G.greet "Ada"
```

Check and evaluate the new entry. No separate resolve step is needed:

```sh
naktam check my_project:default
naktam eval my_project:default  # "Hello, Ada!"
```

`my_project:default` names a target in the current package. Commands that
take an entry, including `why` and both sides of `diff`, also accept a package
directory to select its default target. Without a default, a directory
selects `main.nk`.
Explicit file paths still select that file. Artifact pins come from the
entry file's sibling `naktam.lock` unless supplied explicitly.

Commit `naktam.package.lock` alongside `naktam.toml`. Checking, evaluation,
graph inspection and the LSP consume that lock offline. The digest covers
relative paths and bytes of all dependency `.nk` files, including private
and unlinked modules, not the root project's own sources, generated locks
or `naktam.sources`. Keep symlinks outside dependency source directories.
After editing a dependency's source, public list or manifest by hand, run
`naktam package resolve`. Use `naktam package graph` to inspect the locked
digests and local paths.

### Edit direct dependencies

`package add` and `package remove` edit the nearest enclosing `naktam.toml`.
`--path` starts at your working directory; the resolved directory is recorded
relative to the manifest. `add` rejects an existing alias. To change a Git
revision, use [`package pin`](#change-a-git-pin). To drop an unused alias, run
`naktam package remove Messages`. The removed checkout need not exist unless
another dependency still needs it.

Both commands resolve the **whole** resulting graph, including other changed
local sources, and may fetch missing Git pins. Review the lock diff. They do
not edit imports, artifact pins or frozen snapshots; run `naktam package check`
to catch stale imports. If resolution fails, neither file changes, though a
checkout may stay cached. The two file replacements are individually atomic,
not a single transaction. If writing the lock fails, Naktam attempts to
restore the original manifest.

### Check a package

```sh
naktam package check ../greetings       # no main.nk required
naktam package check                    # public modules and application targets
naktam package check --lib              # only the public modules and their imports
naktam package check --inputs ci.lock   # use one artifact manifest for all checks
```

Unlike `naktam check`, which selects one entry, `package check [DIR]` starts
from the nearest `naktam.toml`. It validates the locked dependencies offline,
then imports every `package.public` module together from an in-memory client.
This checks private helpers reached by the public API, even if no current
application uses that API. Import rules apply: for example, a library may
request a named provider but cannot supply its own flake URL. Unreferenced
private files are not check entries.

Each distinct `[targets]` file is checked separately. Without a `default`
target, an existing `main.nk` at the package root is also checked. `--lib`
skips all applications and requires at least one public module. A package
with nothing to check is an error.

As with `check`, inputs are symbolic. Public modules use the source root's
`naktam.lock`, targets use their own sibling locks, and `--inputs FILE`
replaces those bindings. A library intended to use a consumer's providers
can supply a test manifest instead: for a `Tools` package with `Api.nk`
requesting `cc : O.StoreRef = "input:tools#cc"`, the explicit local key
is `Tools.Api.cc`. Checking never fetches, writes locks, runs a construction
or invokes Nix. Failures identify the public modules or failing target and
include the compiler diagnostic.

### Package-local imports

`[dependencies]` binds names in the package that declares them. For example,
an app can depend on two libraries:

```toml
[dependencies]
Left = { path = "../left" }
Right = { path = "../right" }
```

Both libraries can import `"Base/Api.nk"`. Each declares its own `Base`,
which can point to a different checkout, Git commit or published tree. Neither binding is
available to the app. If the app also needs `Base`, declare it in the app.
Without a declared prefix, `"Base/Api.nk"` remains a relative import. An
app dependency cannot silently replace a library's relative module.

Two paths to the same canonical package directory (including the same store
pin or cached Git commit) share one module and one set of types under different
aliases. Two separate checkouts are distinct, even if their files have the
same contents. For example, a constructor of `Left`'s `Base.Token` cannot
stand in for `Right`'s `Base.Token` unless both use the same declaration.

Version 2 of `naktam.package.lock` records each package's alias-to-instance
mapping. `Left:Base` in the lock or a source snapshot is a diagnostic name,
not new import syntax. A shared instance takes its shortest route from the
app, breaking ties by alias order. Changing which instance a library uses
requires explicit resolution even if no `.nk` file changed.

If the first difference between two types reduces to the same data declaration
name in two instances of the same package, the CLI and editor explain the
mismatch. For example, passing `Right`'s token to a function in `Left` can give:

```text
Package split: `Api.Token` comes from two instances of `Base`.
  expected via `Left:Base` (local path)
  found via `Right:Base` (local path)
```

The note names the declaration behind any type aliases. Point both dependencies
at one checkout, or [upgrade the libraries together](#upgrade-dependencies-together)
so they pin the same `Base` commit. A package bundled inside a Git dependency
is identified by its enclosing pin; two separate copies are still distinct.

A missing dictionary can also reveal a package split. If a directly imported
implementation uses another copy of the requested interface with the same
arguments, the note names the implementation and both routes. This also
works when a provider's prerequisite, rather than the requested dictionary
itself, comes from the wrong package instance. The check includes
record interfaces: dictionary search distinguishes their declarations even
when their fields are identical. The note does not imply that the other
implementation's prerequisites are satisfied.

To [trace one instance](#trace-a-source-dependency), use
`naktam package why Left:Base`. Inspect the entire current graph without
compiling a target or fetching anything:

```sh
naktam package graph --json
```

For an editor using workspace replacements, add `--workspace dev.toml` to see
the same graph. For a rejected `package pin --dry-run --check --json`, the
diagnostic on stderr describes the **proposed** graph. Read the diff on stdout;
`package graph` still shows the unchanged pins.

Start with the root `dependencies`. Each key is a local alias; follow its
`id` into `packages` to see the declared `name`, source `digest`, `public`
modules and that package's own `dependencies`. For example, compare
`packages.Left.dependencies.Base.id` with `packages.Right.dependencies.Base.id`.
If both are `Left:Base`, the two libraries share one instance. If the second
is `Right:Base`, their declarations are distinct even if the names and
digests match. Compare IDs **within** a graph; they can change when routes
change. Git edges include `rev`; published edges include the logical `store`
path. Host paths and repository URLs are omitted. The report describes all
declared source dependencies except builtin `Std`, not just modules linked by
a particular target.

`lock_version` is `null` when no lock is present or required, `1` for a legacy
lock and `2` for a scoped lock. With version 1 the report still shows the
declared edges, not the extra aliases made visible by flat lookup. Inspection
does not write the lock. Missing checkouts and stale locks fail just as they
do for the plain text `package graph` command.

**Migrating:** existing version 1 locks retain flat lookup and the original
whole-directory digest until `naktam package resolve` or `update`. Declare
any dependencies previously used only through another package before
upgrading. Review the new lock and recheck frozen snapshots; a transitive
module may acquire a different logical name. This is independent of the
version of the artifact manifest `naktam.lock`.

### Trace a source dependency

Use `naktam package why ROUTE [DIR]` for declared source dependencies.
Use `naktam why` without `package` for dependencies of a construction's
exports. A source trace works even if the program fails to type-check.

```sh
naktam package why Right:Base
naktam package why Right:Base ./app --json
```

The selector is an instance ID or a chain of local aliases from the consumer,
not a search by package name. If `Left` and `Right` share `Base`, either
route gives the same report:

```text
Left:Base (Base)
  Left (path)
  Right (path)
  Left:Base (path)
  Right:Base → Left:Base (path)
```

The first line identifies the selected instance and its declared name. Each
remaining dependency line is one manifest entry. An arrow points to the ID
to follow for a shared dependency. If the two `Base` checkouts split, the
trace for `Right:Base` omits the unrelated `Left` branch and lists `Left:Base`
under `also named Base`. Trace that ID separately to compare the pins.

`--json` returns `id`, `name`, `digest`, `other_instances` (IDs with the same
declared name) and `edges`. Each edge gives the declaring `owner` ID (`null`
for the consumer), local `alias` and destination `id`. A Git edge includes
`rev`, a published edge includes `store`, and `workspace: true` marks an
effective replacement. Other edges are path
dependencies, including subpackages bundled inside a parent's Git pin.
Follow `id` to the next `owner`. Each edge appears once, in breadth-first alias
order, so shared branches need not be repeated for each route.

The command validates the full graph offline, omits checkout paths and URLs,
and never writes the lock. Add `--workspace FILE` to trace that workspace
instead of the locked graph. A rejected pin preview does not change either.

### Review a source upgrade

For direct Git dependencies, [preview new pins](#change-a-git-pin) in place.
For a comparison across two directories, give each its own resolved lock
and cached checkouts. Compare the dependency graphs before checking the
construction:

```sh
naktam package diff ./approved ./candidate
naktam package diff ./approved ./candidate --json
naktam diff ./approved ./candidate --json
```

`package diff` validates both source locks offline. It needs no target or
artifact inputs, so it also works if the candidate no longer type-checks.
It follows matching aliases from the two roots rather than matching by
package name, digest or checkout path. The JSON report contains:

- `changes`: a `route`, `field`, `before` and `after` for each difference.
  `dependency` with a `null` side marks the first added or removed edge;
  `rev` compares Git pins and `store` compares published source pins.
  Each paired instance reports its `name`, `public`,
  `digest` or diagnostic `id` changes once. `<root>` covers the package name
  and lock version, **not** edits to the root's own modules.
- `splits`: for each old ID now reached as multiple new IDs, a map from
  each new ID to one route witnessing the change. For example,
  `{"Data":{"Data":"Data","Right:Data":"Right:Data"}}` means the app
  and `Right` used to share `Data` but now use distinct instances.
- `merges`: the reverse, keyed by new ID. A shorter route can change an
  `id` without changing sharing. Only aliases present on both sides are
  evidence for a split or merge.

The comparison uses the same portable metadata as `package graph --json`.
It does not compare repository URLs or local paths. A dependency edit need
not affect any export. Use [construction comparison](#compare-two-constructions)
to check the actual impact; pass `--frozen` if both projects have snapshots.
Both commands return success for a completed comparison, even with changes.

### Pin a Git dependency

Set `commit` to the full lowercase Git commit ID, not a branch or tag.
Use an HTTPS URL for a shared repository:

```sh
naktam package add Lib --git https://example.org/team/lib.git --rev "$commit"
```

The resulting entry looks like this:

```toml
[dependencies]
Lib = { git = "https://example.org/team/lib.git", rev = "<40 hex digits>" }
```

For local testing you can also pin a `file:///` URL. Git dependencies of
fetched packages must use HTTPS. They cannot refer to another checkout on
the consumer's machine.

### Bundle a subpackage with a Git checkout

A package can carry a smaller source package in the same repository. For
example, put the parent modules in `src/` and the child manifest and modules
in `packages/ports/naktam.toml` and `packages/ports/src/`. Add this to the
parent manifest:

```toml
[dependencies]
Ports = { path = "packages/ports" }
```

When fetched, `path` must descend into a subdirectory of the declaring
package, without `..` or a symlink to another checkout. These restrictions
also apply to the child. Keep their source roots disjoint. The child has its
own public modules and digest, but travels with the parent's commit. It is
not a separate Git pin: replace or upgrade the parent to change it.

If two independently fetched libraries need to exchange values of a type
declared in `Ports`, pin the **same standalone Ports commit** in both
manifests instead. Bundling separate copies gives them distinct declarations
even when the bytes match. Inspect the instance IDs with `package graph --json`.

### Change a Git pin

To try another commit of an existing direct dependency, keep the same alias
and URL. Set `next` to the full lowercase commit ID and run from the consumer:

```sh
naktam package pin Lib --rev "$next" --dry-run
naktam package pin Lib --rev "$next" --dry-run --json
```

`pin` first verifies the current source lock offline. If you just cloned the
project, run `naktam package restore` first. A stale lock is an error, even
when `next` is the current revision. The preview can fetch the candidate and
its dependencies into `.naktam/deps`; it does not edit the manifest, source
lock, artifact bindings or frozen snapshot.

The report uses the [same format as `package diff`](#review-a-source-upgrade).
Look for `split` and `merge` lines as well as revision and digest changes.
For example, if `Left:Data` and `Right:Data` stop sharing one instance, the
two libraries may now export incompatible types even if the module bytes
are identical. By default `pin` checks the source graph, not the program.

Add `--check` to test that the consumer still compiles **before** changing
either file:

```sh
naktam package pin Lib --rev "$next" --dry-run --check
naktam package pin Lib --rev "$next" --check    # apply only if checks pass
```

This runs the same [public module and target checks](#check-a-package) as
`package check`, using the candidate's import scopes in memory. It checks
the consumer, not every dependency's test targets. Add `--inputs ci.lock`
to supply symbolic artifact bindings. No construction runs. Even
when the requested revision is already pinned, `--check` still runs.

If the graph resolves but the program fails to check, the command exits
nonzero, writes the diff to stdout and the diagnostic to stderr, and leaves
the manifest and lock untouched. `--json` keeps stdout machine-readable in
this case. A successful preview does not authorize a later command: repeat
`--check` when applying to verify the graph that will actually be written.

Applying writes the selected `rev` and the resulting source lock. Pinning
the current revision leaves both files untouched. Pin the previous commit
to go back. To change a transitive pin, update the package that declares it,
then pin its new release in the consumer.

### Upgrade dependencies together

Suppose an app imports `Data` directly and passes a `Data.Member` to
`Repack`. If `Repack` imports the same declaration through its own `Data`
pin, upgrading either one first can break the call. Choose a `Repack`
release that already pins the desired `Data` commit and change both direct
dependencies in one command:

```sh
naktam package pin Data --rev "$data" Repack --rev "$repack" --dry-run --check
naktam package pin Data --rev "$data" Repack --rev "$repack" --check
```

Repeat `NAME --rev REV` once per direct alias, in any order. Options such as
`--check`, `--inputs`, `--dry-run` and `--json` apply to the whole command.
The diff compares the locked graph with the final graph. Naktam never installs
or checks an intermediate combination. The command rejects duplicate names,
unknown aliases and local path dependencies. If any revision fails to resolve
or a requested check fails, none of the pins change. Successful edits use the
same [manifest and lock replacement](#edit-direct-dependencies) as `package add`.

### Publish a local source graph

`naktam package publish PLAN DIR [--inputs FILE]`
checks the packages and publishes one **Nix store closure per entry**.
It requires a writable Nix store with `nix-command` enabled, not Git. It
builds only the entry text objects, not the products described by the
packages. It neither evaluates Nix expressions nor contacts Git repositories.

Put the plan at the common root of the participating packages. For example,
with two entry packages and their shared libraries under `projects/`, write
`projects/publish.toml`:

```toml
version = 1

[entries]
filter = "filter-release"
pack = "archive-release"
```

```sh
naktam package publish projects/publish.toml release
entry=$(readlink release/filter)
nix-store --query --references "$entry"
naktam package checkout release/filter fresh
naktam package graph fresh --json
```

Each plan key names an out-link in the new directory. Values name package
directories relative to the plan. The output parent must exist.

- Use relative paths within the plan directory for packages you own and
  [pinned store trees](#pin-a-published-source) for
  packages maintained elsewhere. Builtin `Std` stays builtin. Cycles and
  distinct local directories with the same package name are rejected.
- Review the source locks of **all** packages with dependencies before
  publishing. Publication copies them byte for byte. A missing or stale
  lock fails the release; resolve and review changes in the workspace first.
- Keep the output outside the source directories. The publisher includes
  all `.nk` modules under each declared source root, including private and
  untracked modules, and the fallback `main.nk` when applicable. It omits
  `.git`, `.naktam`, artifact locks, build results and non-module assets.
  Review the files and manifests before sharing them.

Dependencies are staged before their importers. Nix computes each source
address with `nix store add --dry-run`. In the staged manifests only, local
paths become exact `store` pins. The publisher checks every local package's
public modules and targets against the reviewed source lock before adding any
trees. On success it prints `NAME /nix/store/…-naktam-NAME` for each local
package. `--inputs FILE` supplies symbolic artifact bindings, not distributed
files.

A **tree path** identifies one immutable source directory. A **release entry**
is a checked Naktam text output with real Nix references to the root tree
and its distinct dependencies, sorted by store path after the root. Transfer
the entry, not a tree: literal paths in source files are not Nix references.
Two entries that need the same snapshot refer to the same store path.
The out-links are GC roots. Keep them **at their original locations** while
you need the releases. Removing a link releases that root; Nix decides which
objects remain reachable. A published checkout gets its own root.

### Check out a published entry

`naktam package checkout ENTRY DIR` accepts the publisher's out-link or its
exact `/nix/store/…` target. Use a trusted entry path: it selects the root
and therefore the lock being checked. The entire closure must already be in
a locally accessible Nix store. Use `nix copy` to transfer missing paths
under your usual signing and trust policy. A newly built entry may require
signing before another store will accept it:

```sh
# Sender: communicate this exact entry path to the recipient.
entry=$(readlink release/filter)
nix copy --to "$destination" "$entry"

# Recipient: check out from the local store and inspect the dependency paths.
naktam package checkout "$entry" client
naktam package graph client
```

Only the **entry package** is copied into the editable `client/` directory.
Each `client/.naktam/deps/STORE-BASENAME` is a symlink to a read-only Nix source tree.
Consumers of the same tree share files, not just identical contents. To edit
a dependency, [use a workspace](#develop-against-local-checkouts) pointing at
a separate development checkout. Do not modify the store.

Checkout verifies the entry's references, asks `nix store verify` to check the
content-addressed trees together, then checks the editable copy, root lock and
exact dependency closure. It needs Nix with `nix-command` and permission to
register a GC root, but no Git. Keep the local store accessible afterwards. Checking, linking, evaluation and native
editor loading read the trees directly without invoking Git or Nix. Physical
store paths do not enter package locks or frozen source identities.

`client/.naktam/entry` is a Nix GC root for the complete entry. Removing the
publisher's link will not invalidate the checkout. Nix tracks the root by its
absolute location: to relocate, check out again at the new location before
removing the old checkout. To repair missing dependency links, run
`naktam package restore client` with the same store configured. It uses the
manifest's store pins, not Git URLs or another working copy. Deleting the
checkout releases its root; collection remains Nix's job.

### Pin a published source

Use the **tree path** printed by `package publish` in your `naktam.toml`.
For example, this is a pin from the compression collection:

```toml
[dependencies]
Release = { store = "/nix/store/2fk4hcy8wcl60jxrlpgp023sbsn2aikk-naktam-ToolRelease" }
```

First make the upstream entry available locally with `nix copy` if needed.
Run `naktam package resolve` after editing the manifest and review the source
lock. `package graph --json`, `package why` and `package diff` report the
logical store path, never the machine's physical store location. Repeated
pins share an instance; two distinct pins can have identical module bytes
and still define different types. Keep the lock and the pins under review.

Publish the downstream plan normally. Its entry references only the required
trees, not whole upstream releases. The publisher checks the trees directly
from the store, never from the developer's `.naktam/deps`. Missing pins and
stale locks fail publication. Individually restored store pins are retained
under `.naktam/roots/`; remove an unused pin's root when discarding it.

Git pins remain available for development and explicit Git acquisition.
A publication accepts only workspace paths, store pins and builtin `Std`.
Publish external libraries independently before pinning them in a release.
To migrate an experimental Git-snapshot publication, remove `base` from the
plan, republish dependencies first, and replace synthetic Git edges with the
printed store pins. Republish the entry; old Git-based entries are not the
new format. No upstream search path or `--upstream` option is needed.

### Restore sources after cloning

With a committed `naktam.toml` and `naktam.package.lock`, run:

```sh
naktam package restore          # restore missing pins, validate the graph
naktam package graph --json     # inspect it offline
```

`package restore [DIR]` works for a library without a target or `main.nk`.
It follows the Git and store pins in the manifests and checks the source
digests and public modules against the package lock. Version 2 also checks
dependency edges, including which libraries share an instance. Local
path dependencies must already exist. It does not rewrite locks, compile the
package or read artifact pins. Restoring a Git pin requires Git; restoring a
store pin requires the exact local Nix tree and never falls back to Git.
If dependencies are present, `package restore` needs neither tool. Use
`package graph` for a read-only check.

If the lock is missing for a package with dependencies or no longer matches,
restore fails. Use `package resolve` or `package update` only when you intend
to generate a new lock and review it. Plain `naktam sync` is an alias for
package resolution. Use [`sync --locked`](#restore-locked-inputs) when you
also want to check an entry and restore its artifacts from `naktam.lock`.
Checking and editor loading never fetch sources.

### Develop against local checkouts

Use `--workspace FILE` to try unpublished edits without repinning the
consumer. First run `naktam package restore` and `naktam package graph --json`
in the consumer. Suppose the app and `Repack` both use the same Git checkout
of `Data`. Put this in `dev.toml` beside the consumer's `naktam.toml`:

```toml
[replace]
"Repack:Data" = "../member"
```

The key follows **import aliases in the locked graph**. Here it means
“follow `Repack`, then follow its `Data` import.” Every edge to that same
checkout, including the app's direct `Data` import, now uses `../member`.
Another `Data` at a different revision stays pinned. The route selects the
current instance, not a permanent commit ID; review it after upgrades.

```sh
naktam package graph --workspace dev.toml --json
naktam package why Repack:Data --workspace dev.toml
naktam package check --workspace dev.toml
naktam package diff . . --right-workspace dev.toml  # sharing and source changes
naktam diff . . --right-workspace dev.toml          # effect on construction outputs
```

Paths in `[replace]` start at the workspace file's directory. Point to a
**package directory**, not `src/`. The declared package name must match.
Each local package supplies its own public modules and dependencies, including
relative paths to other checkouts. For example, to develop both packages,
use `Data = "../member"` and `Repack = "../repack"` in `[replace]`. If the
local Repack imports `../member` by path, both imports still share one set
of declarations. Do not also list `"Repack:Data"`: two selectors for one
locked instance are ambiguous. An unused replacement is an error.

The workspace is explicit and offline. It requires a verified version 2
source lock and installed Git or store dependencies, including any introduced
by local edits.
Naktam never discovers `dev.toml` automatically. Without the flag the original
lock applies. Workspace graph JSON reports `lock_version: null` and lists the
effective IDs under `replacements`; replaced edges no longer claim a Git
`rev` or a `store` pin.

`package check`, `package graph`, `package why`, `check`, `explain`, `eval`, `types`,
`graph`, `inspect` and `why` accept `--workspace`. Use `--left-workspace` or
`--right-workspace` with `package diff` and `diff`. The source comparison works even if the local
program fails to check. `--frozen` still verifies the linked sources where
supported. Workspaces cannot be combined with `--library` or used for writing
locks, freezing, registration or builds.

### Use a package workspace in the editor

Use the same `dev.toml` as the CLI. Restore the consumer's locked sources first.
List the consumer first, then the replacement and any other local packages it
depends on. For `/work/consumer` and `/work/member`:

- **VS Code:** Open both folders in a trusted multi-root workspace and set
  `"naktam.server.workspace": "dev.toml"` in the workspace settings. Leave
  `naktam.server.libraries` empty.
- **Neovim:** With `nvim-naktam` on `runtimepath`, configure the shared server
  before opening either package:

  ```lua
  require('naktam').workspace('dev.toml', { '/work/consumer', '/work/member' })
  ```

Both extensions can use their bundled WebAssembly server or a native
`naktam-lsp` with workspace support. In workspace mode WebAssembly mounts only
the listed folders. Put the workspace file inside one of them; there is no
need to expose `/work` itself.

For other clients, start `naktam-lsp` with the consumer as the editor root.
Pass the same file as `--workspace` in the client's `initialize` request:

```json
{
  "rootUri": "file:///work/consumer",
  "initializationOptions": { "workspace": "dev.toml" }
}
```

The workspace path can be absolute or relative to `rootUri`. In this example
`../member` in `/work/consumer/dev.toml` selects `/work/member`. The server
uses the CLI's offline resolver. Restore the locked sources first and do not
combine a workspace with `initializationOptions.libraries`. No workspace file
is loaded unless requested.

Send the consumer and sibling buffers to **the same server** for live
diagnostics, definitions and references. Unsaved `.nk` buffers take priority
over disk until closed. Send `workspace/didChangeWatchedFiles` when the
workspace file, package manifests, locks or external sources change on disk.
The server reloads the graph without discarding open edits. If resolution
fails, open files show the error and navigation pauses until the next
successful reload. It never falls back to the previous checkout or fetches
the missing dependency. A sandboxed server also needs filesystem access to
the workspace file and all selected checkouts.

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

### Compare dictionary choices

Use `naktam diff LEFT RIGHT --resolutions` to see which automatic dictionary
choices changed alongside the construction report. Text shows changed
requests in the entry files, or `resolutions: unchanged`. Like
[`explain`](#explain-dictionary-choices), each request includes its selected
prerequisites. `--all` adds requests from imported files as well as the
detailed construction comparison.

For example, a policy can stay the same while one of its inputs changes:

```text
resolutions:
  main project/left.nk:6:11 → project/right.nk:5:11
    Lib.Policy via Lib.policy [import] (prerequisites changed)
      Lib.Input via here [local] → Lib.fallback [import]
exports:
  default: unchanged
```

The checker selected a different binding, but both supplied the same value.
Conversely, changing the value of `here` or an artifact pin can affect the
graph without changing any selections. Passing a dictionary explicitly
removes that search, even if the resulting graph is identical. These are
two independent comparisons, not a claim that a search caused an export
to change.

`--resolutions --json` adds a `resolutions` array including unchanged
requests. Roots have a `declaration`; each node has `before` and `after`
selections (`null` on an absent side), `prerequisites` and a `status`:

- `added` or `removed`: only one side has the request or prerequisite.
- `changed`: the goal, provider name or scope changed. Renaming a local
  binding counts; editing its definition in place does not.
- `prerequisites_changed`: the selection itself matches but a descendant differs.
- `unchanged`: the selection and its prerequisites match.

Roots are paired by linked declaration name and displayed goal, in source
order for repeated requests. Moving lines or changing the entry filename
doesn't count as a change. Inserting another request for the same goal in
the same declaration can shift later pairs. Prerequisites are compared by
parameter position. Locations are for navigation, not identity; matching
names and scopes don't establish that two definitions have the same body
or package revision.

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
The [example scope checker](../crates/xtask/src/review.rs) permits only this
redirect and the optimization change, rejecting changed inputs, sharing or
unresolved results. Run the checker, CLI and baseline from a trusted checkout:

```sh
cargo build --locked -p naktam-cli
cargo xtask review-scope pkgs/local.nk   # accepts
cargo xtask review-scope pkgs/shared.nk  # rejects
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

## Name an input provider

Use `[inputs.NAME]` in the entry package's `naktam.toml` to separate the
location of an artifact from its use in a construction. Unlike `[dependencies]`,
these are not Naktam source modules. For example:

```toml
[package]
name = "Editor"

[targets]
default = "Main.nk"

[inputs.tools]
type = "flake"
url = "path:../tools"

[inputs.theme]
type = "git"
url = "https://example.org/team/editor-theme.git"
rev = "0123456789abcdef0123456789abcdef01234567"
name = "editor-theme"
```

Replace the example locations and commit with your own. In `src/Main.nk`,
import each provider once and select members in `main`:

```haskell
!{ tools = "input:tools^out", theme = "input:theme" }
main = pure { editor = tools.editor, theme }
```

This is equivalent to using typed imports for the same two artifact keys:

```haskell
!{ O = "Std/Object.nk",
   editor : O.StoreRef = "input:tools#editor^out",
   theme : O.StoreRef = "input:theme" }
main = pure { editor, theme }
```

- **Flake:** by default `input:tools#editor` selects a producer; `^out` selects its
  `out` output. Nested paths such as `#plugins.editor^dev` work too. `url`
  can be a registry name, local flake or remote reference such as
  `git+https://example.org/team/tools?ref=stable`. Put the selector in the
  import, not in `url`. Relative references in `naktam.toml` are relative
  to the package directory, even if the entry is under `src/`.
- **Git:** `input:theme` is a direct store reference, not a collection. Use
  HTTPS or `file:///`, a full lowercase commit ID, and optionally a store
  `name` (defaults to the provider name). The same checkout rules as for
  [inline Git imports](#import-a-nix-package) apply.
- **Manifest:** replace just `[inputs.tools]` above with the following to
  use an existing object manifest, for example one emitted by `naktam add
  --manifest tools.lock`. No changes to `Main.nk` are needed.

  ```toml
  [inputs.tools]
  type = "manifest"
  path = "tools.lock"
  ```

  The path is package-relative. `#editor` copies the exact `editor` binding
  (producer, selected output or direct object). `#editor^out` selects `out`
  from a producer or accepts that same selection. It cannot change an already
  selected output or select an output of a direct object. Only the imported
  identities are copied, not the upstream acquisition recipes.

`naktam check` and the language server infer the shapes without running Git
or Nix. Before locking, a manifest provider needs its local object manifest
to determine those shapes. `naktam lock` validates the selected objects and
records their providers and identities in `src/naktam.lock`. Unused providers
are not fetched. A change of provider requires `naktam lock --update`, even
when both providers export identical objects. Commit the updated lock.
After locking, checking and [locked sync](#restore-locked-inputs) can use
the copied manifest identities without the original file. If one of those
objects is missing, its producer must provision it separately.

### Optional manifest members

A typed import can make **one member** of a named manifest optional:

```haskell
!{ extra : Maybe (Ref Text) = "input:tools#notice" }
main = (\{ Nothing => store (pure "No notice"); Just file => pure file; }) extra
```

If the manifest contains no `notice`, the reader is still checked, but
`Nothing` adds no input to the graph or exported Nix function. All imports
of that key must be optional. For example, a `tools.notice` namespace use
in another module makes it required. An unreadable manifest, an invalid
selector or a present object of the wrong kind is an error, not a fallback.
This does not probe flakes or suppress Git or Nix acquisition failures.

`naktam lock` records a missing member as an `absent` entry in the v5
provider table, not a fictitious object. This lets a locked consumer work
without the upstream manifest even when no members were present. Adding or
removing the member requires `naktam lock --update` and invalidates a frozen
snapshot. Explicit `--inputs` bypasses provider lookup and uses the supplied
manifest's membership instead.

### Select members from an input namespace

An unannotated `input:` import exposes a provider to the file's definitions and exports.
It does not enumerate or import the entire collection. For example:

```haskell
!{ producers = "input:tools",
   apps = "input:tools^out",
   bins = "input:tools^bin",
   plugins = "input:tools#plugins^out" }

main = pure {
  compiler = producers.cc,
  editor = apps.editor,
  lint = bins.shellcheck,
  search = plugins["search-plugin"]
}
```

| Expression | Key in `naktam.lock` |
| --- | --- |
| `producers.cc` | `input:tools#cc` |
| `apps.editor` | `input:tools#editor^out` |
| `bins.shellcheck` | `input:tools#shellcheck^bin` |
| `plugins["search-plugin"]` | `input:tools#plugins.search-plugin^out` |

Without `^OUTPUT` or a [default output](#set-provider-defaults), a producer stays a `ProducerRef`; direct objects and
already selected outputs are `StoreRef`s. `^OUTPUT` selects that output of
each referenced producer. A Git input is a single `StoreRef`, used by its
alias without a member. Keep a typed import for optional inputs, custom
readers or selectors outside the namespace syntax.

Dots and literal lookups form a static path. For instance,
`apps.plugins["search-plugin"]` and `plugins["search-plugin"]` above share
one graph input and one pin. Use one component per lookup, not a computed
string. A local binding can shadow the namespace. `graph` and
`why` use the first local slot for each key, e.g. `input:bins.shellcheck`.

Try `naktam graph examples/providers` with the [offline example](../examples/providers/naktam.toml).
Switching from typed imports to namespaces preserves existing lock keys but
changes local labels and source text, so regenerate frozen snapshots.

### Set provider defaults

Move a common path and output into the entry package's `naktam.toml`:

```toml
[inputs.plugins]
type = "flake"
url = "path:../tools"
prefix = "editor.plugins"
output = "out"
```

```haskell
!{ plugins = "input:plugins", commands = "input:plugins#extras^bin" }
main = pure { search = plugins["search-plugin"], lint = commands.lint }
```

| Expression | Logical lock key | Upstream member and output |
| --- | --- | --- |
| `plugins["search-plugin"]` | `input:plugins#search-plugin` | `editor.plugins.search-plugin^out` |
| `commands.lint` | `input:plugins#extras.lint^bin` | `editor.plugins.extras.lint^bin` |

`prefix` and `output` are independently optional on **flake** and **manifest**
providers. They also apply to typed requests and to imported modules. Git
trees are single objects and accept neither option.

- `prefix` is a dot-separated path of static member names. A path in the
  import extends it. Absolute selectors like `#.editor` require an unprefixed
  provider.
- A written `^OUTPUT` overrides `output`. To request the whole producer,
  use a provider without a default output. An output cannot be selected from
  a direct store object or changed on an already selected manifest object.
- The lock records defaults with the provider, not in the logical key. Run
  `naktam lock --update` to accept changed defaults for existing pins. Distinct
  keys that select the same flake attribute share one upstream evaluation.

### Derive a provider

Use `from` to share one upstream declaration across several namespaces.
For example, the `plugins` provider above can be written as a view of `tools`:

```toml
[inputs.tools]
type = "flake"
url = "path:../tools"
output = "out"

[inputs.plugins]
from = "tools"
prefix = "editor.plugins"

[inputs.commands]
from = "plugins"
prefix = "extras"
output = "bin"
```

```haskell
!{ plugins = "input:plugins", commands = "input:commands" }
main = pure { search = plugins["search-plugin"], lint = commands.lint }
```

`plugins` inherits `out`. `commands` appends `extras` and overrides the
default, so `commands.lint` selects `editor.plugins.extras.lint^bin`.
An explicit `^OUTPUT` in an import still takes precedence.

`from` names another input in the same `naktam.toml`, not a URL or a lock
key. Declaration order doesn't matter. Views accept only `from`, `prefix`
and `output`; the chain must end at a flake or manifest, not a Git tree.
Missing parents and cycles are errors, even for unused views. Validation
doesn't fetch providers or open unused object manifests.

Lock entries use the requested name, e.g. `input:commands#lint`. The lock
stores the resolved provider, not the chain of names. Replacing a repeated
URL with an equivalent `from` leaves the lock unchanged. Changing an inherited
URL, prefix or output that affects an existing pin requires `lock --update`.
Views of the same flake share a pinned revision and evaluation batch.

See the [offline example](../examples/providers/naktam.toml) for a view that
selects outputs while leaving the original producers available.

### Browse inputs

From your package directory, list declared providers or the immediate members
of a namespace. For example, with the providers above:

```sh
naktam inputs                            # commands, plugins, tools
naktam inputs plugins                    # known names, offline
naktam inputs plugins --refresh          # explicitly enumerate the flake namespace
naktam inputs plugins --search search    # case-insensitive substring
naktam inputs plugins.extras --json      # sorted JSON array, one level deeper
```

Use `--entry FILE` to select a different entry, directory or `Package:target`.
Listing doesn't compile the program, so it works while the source is incomplete.
`inputs` is a discovery command, separate from the `--inputs FILE` override.

By default, discovery reads only matching lock entries, local object manifests
and previously cached names. A Git tree is one object, not a namespace.
`--refresh` requires a named flake. It uses the recorded flake revision when
available, otherwise the configured reference, which may require network
access. Nix lists attribute names under `packages.<system>`,
`legacyPackages.<system>` and the root, applying the provider's prefix. It
doesn't evaluate each member or build packages. Only static member names are
shown. A name may be a subnamespace, not a producer; discovery does not
guarantee the existence of a particular output.

The full list for that level is cached under `.naktam/inputs/` even when
`--search` filters the display. The cache is local to the package and keyed
by the flake reference, pin and member path. Refresh after changing Nix systems
or updating an unpinned source. Deleting the cache has no effect on checking,
locking or builds. Discovery never writes `naktam.lock`.

The native and WASM language servers use these same local names for `plugins.`
and nested projections. Selecting `search-plugin` inserts `["search-plugin"]`
in place of the dot and any partial identifier. Completion never invokes Nix
or Git. If a module has no sibling lock, suggestions use the default entry's
lock when available. Open the package root so the WASM server can see its
manifest and cache.

### Request inputs in a module

Keep the list of tools with the feature that uses them. For example, given
the `plugins` view above, `src/Editing.nk` can select a plugin itself:

```haskell
!{ plugins = "input:plugins" }
search = plugins["search-plugin"]
{ search }
```

`src/Main.nk` imports the result without passing a package record:

```haskell
!{ Editing = "Editing.nk", tools = "input:tools" }
main = pure { editor = tools.editor, plugin = Editing.search }
```

Run `naktam lock` on the **entry**. Its `naktam.toml` chooses providers and
its sibling `naktam.lock` records pins, including those requested through
other modules or package dependencies. A library cannot introduce a download
URL: use `input:NAME` there, not an inline `nix:` or `git:` key. A typed
request such as `editor : O.StoreRef = "input:tools#editor^out"` is available
to definitions throughout the imported module. In the entry, typed bindings
remain local to `main`.

Discovery follows source imports, not runtime execution. It includes references
in unused definitions, exports and conditional branches of linked files, but
ignores unrelated files. Two modules requesting the same key share one slot;
different outputs such as `^out` and `^bin` stay distinct. Entry labels take
precedence, then the first requesting module supplies a qualified label such
as `Editing.plugins.search-plugin`. Use that label in `graph`, `why` and
explicit overrides. Moving a request between files can change labels without
changing any lock keys. Regenerate frozen snapshots after moving it.

Try `naktam graph examples/providers/src/Modular.nk` without Nix to see the
[module](../examples/providers/src/Tools.nk) and [entry](../examples/providers/src/Modular.nk)
working with a local manifest.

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
- `git:URL#COMMIT/NAME` imports a Git checkout as a direct store reference.
  Use HTTPS or a local `file:///` URL, a full lowercase 40-digit commit ID,
  and a Nix store name. For example:

  ```haskell
  !{ O = "Std/Object.nk",
     plugin : O.StoreRef = "git:https://github.com/naktam-community/nvim-naktam#ca7071ea5e39f949fa9b4fb35139a5ec24519ad9/nvim-naktam" }
  main = pure { plugin }
  ```

  `lock` checks out just that commit with Git, removes `.git`, and runs
  `nix store add-path --name NAME`. As with source packages, Git symlinks
  become plain files containing their targets and submodules aren't fetched.
  The key records the recipe; its binding records the exact store path.
- `check`, `explain`, `inspect`, `graph` and the editor infer the input shape without
  running Nix. `build`, `add`, `freeze` and `--frozen` require concrete
  bindings. Changing a source string cannot reuse the old key. Explicit
  `KEY=OBJECT` or `--inputs` overrides replace **all** bindings; they may
  use the local import names instead of source keys.

With `nix-command` and `flakes` enabled, `lock` checks the program, resolves
each flake once, evaluates derivation paths with import-from-derivation
disabled, and validates the requested outputs before atomically writing.
Ordinary dotted package names on the same pinned flake are evaluated in
batches. Multiple outputs of one package share a lookup. Nix still resolves
single targets and special selectors (such as `#.name`) individually.
Run `naktam lock . --timings` to print the number of pinned flakes, distinct
package targets and `nix eval` calls to stderr, with elapsed times for pinning,
evaluation and validation/writing. These times exclude program checking.

Projects with flakes or named inputs use a v5 lock: a JSON provider table above the ordinary
object lines records named input declarations and stores each pinned flake URL once. A pin lists the flakes it
covers, or exact keys if siblings use different revisions of the same flake.
The CLI still reads v1–v4. Running `lock` on a v4 flake project upgrades
the format; use a v5-aware CLI and language server to read the new file.
Re-running `lock` reuses the provider even when you replace all its selectors,
and rejects changed identities. Use `naktam lock --update` to refresh the
entry's flakes. Unrelated bindings are preserved, since siblings can share a
lock. Ordinary keys in a mixed project must already be bound.

### Restore locked inputs

```sh
naktam sync --locked     # restore missing inputs for the default entry
naktam sync --offline    # check availability and named outputs without fetching
naktam build             # realize the desired export separately
```

Both flags accept an entry file, directory or `Package:target`. Neither command
writes `naktam.package.lock` or `naktam.lock`. `--offline` also works together
with `--locked` and disables fetching. Plain `sync` updates the **source package**
lock only; it does not restore artifacts.

`sync --locked` fetches missing Git source packages and checks the locked module
digests and dependency graph. After verifying the entry, it uses `nix-store`
to find missing derivations and direct store objects. It evaluates only the
missing flake targets at their recorded URLs, restores missing Git snapshots,
and rejects any changed identity or missing output. It does not build outputs
or acquire unrelated artifact pins. Build and registration never resolve flakes
implicitly. Ordinary `check` is symbolic and does not require a Nix store.

Pins are not GC roots. A literal store path or a manual binding has no recipe:
provision it separately if missing. Local path dependencies and `file:///`
repositories must be available on the machine when needed.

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
  the two producers. `--inputs FILE` instead loads a required manifest. It
  cannot be combined with positional bindings or the implicit sibling lock.
- To keep a toolchain and a generated selection independent, repeat
  `--inputs` on entry commands such as `check`, `graph`, `freeze`, `add`
  and `build`. For example, `naktam graph main.nk --inputs tools.lock
  --inputs plan.lock` uses the union of their object bindings. The files
  can use different manifest versions. All keys must be disjoint, even
  when the values agree. Nothing is written back to either file.
  `why` accepts the same inputs. With `diff`, shared `--inputs` apply to
  both sides and `--left-inputs` or `--right-inputs` add bindings to just
  one side. For example, compare two selections with `naktam diff main.nk
  main.nk --inputs tools.lock --left-inputs a.lock --right-inputs b.lock`.
  `lock`, `package` and `export` still take at most one manifest.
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

When a file chooses which tools to run, you can construct `B.workspaceBytes`
after reading it. If the body consists of `Cmd.execute` calls followed by a
final `Cmd.capture`, only the chosen commands and their inputs go into the
worker. You can also use `Cmd.capture` alone. A file used only to make the
choice is still a generator input, not a worker input. If you transform the
captured bytes inside the workspace, Naktam keeps the general callback and
its dependencies instead. See [the two cases](../tests/build/late-workspace.nk).

The [native compiler](../BUILD.md#native-execution) directly lowers checked
closures, operations and captured environments to Cranelift. Its internal
linker combines application code with a runtime built once with Naktam.
Registration does not invoke an external compiler, linker or `ldd`.
Ordinary constructions do not need the [low-level word interface](internals.md#low-level-machine-code).


## Measure review scalability

`cargo xtask bench-review` builds deterministic deep diamond and wide fan-out
fixtures without the store. It checks report determinism, producer comparison
counts, sharing and reverse dependency results while printing median time and
JSON size. Run a small correctness pass with `cargo xtask test-review`; use
`cargo xtask bench-review` for three 2,048-node measurements. These times are
machine- and build-profile-dependent.

## Export a package flake

Use `export` to **publish an already configured construction**. The program
is still checked and replayed in Naktam. Export does not run Nix, resolve a
registry, register derivations or read store contents. Restore source libraries
first if necessary. The consumer only needs Nix with flakes.

```sh
# Run from this repo. The example produces an executable file, not a bin/ tree.
dir=$(mktemp -d)
naktam export flake examples/native.nk --output "$dir"
naktam export flake examples/native.nk --output "$dir" --check
nix flake check --no-build "$dir"
"$(nix build --no-link --print-out-paths "$dir")"
```

For a project producing `bin/my-editor`, generate in a clean destination:

```sh
naktam export flake . --output . --main-program default=my-editor
# In a Git checkout, add the expressions and any executable naktam-builder-*
# files before asking Nix to evaluate the working tree.
git add flake.nix naktam.generated.nix
for file in naktam-builder-*; do if test -f "$file"; then git add "$file"; fi; done
nix flake lock                 # track flake.lock too, if inputs were used
nix run . -- --version
nix shell . -c my-editor --version
```

`flake.nix` exposes `packages.<system>.<export>` only. Repeat `--main-program
KEY=CMD` to set `meta.mainProgram` on other launchers. It neither renames a
binary nor changes its derivation. `--system` defaults to `x86_64-linux` and
selects the provider namespace; it is not a cross-compiler. An exported local
derivation must target that system. `naktam.generated.nix` contains the graph,
not a call back into Naktam. Shared nodes are let-bound once. Contextual strings
select the requested outputs, including non-default ones. Native workspaces
and published executables may need adjacent content-addressed builder files.
Keep their executable bit. Review and trust them as you would other builders;
the Nix consumer does not recheck the `.nk` source.

Named and inline flake imports use simple dotted selectors. Lookup tries
`packages.<system>`, `legacyPackages.<system>`, then the root; a leading dot
selects only the root. Inputs with identical URLs are shared. Pinned HTTPS Git
trees become non-flake inputs with the original store name. Use immutable
source URLs where possible. **The Naktam lock and flake.lock are independent**:
`nix flake lock` resolves the latter, not the former. A moving provider, a
changed builder toolchain or an overridden flake input can change identities.
To check a release, run the same export command with `--check` (no writes),
then `nix flake check --no-update-lock-file --no-build`. Compare `naktam add .`
with `nix eval --json .#packages.x86_64-linux --apply 'ps: builtins.mapAttrs
(_: p: p.drvPath) ps'` for producer exports; for a selected export compare
both the producer and `outputName` with the `drv:…^NAME` notation. Identical
store outputs can use the same ordinary binary caches. Freshness checks cover
expected generated files, not the Nix lock or unused old builders. Remove
unreferenced builders when publishing. Generated expressions will not overwrite
handwritten Nix files.

### Supply your own Nix inputs

`naktam export nix examples/providers --output packages.nix` emits a function
instead of a flake. It also works for local providers and manifests. Import it
from an existing Nix expression, passing the exact **local keys** shown by
`naktam graph` (not necessarily the upstream attribute names):

```nix
pkgs: import ./packages.nix {
  "tools.hello" = pkgs.hello;
  "tools.bash" = pkgs.bash;
}
```

Pass whole derivations even for `^bin` or `^dev`; the function applies the
selection. For a direct store input, pass a path or contextual source string,
not an untracked literal store path. `--inputs FILE` supplies a manifest for
checking the function's input shapes; identities are not embedded. Both
commands accept `--library NAME=DIR`. Direct store exports are values, not
flake packages. Collections discovered by reading artifacts, deferred
selections and generator RPC need native registration (`add --manifest`),
not import-from-derivation. The older `emit` interface remains unchanged.
