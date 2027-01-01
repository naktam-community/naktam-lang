# Build: constructing and realizing objects

Start with [computation and explicit persistence](docs/computation.md) for
a document pipeline that compares different persistence boundaries.

Write `main` as a single computation. `Build a` describes how to obtain a
value. `Ref a` identifies an immutable artifact with a checked interpretation.

```haskell
!{ page : Ref Text = "article" }
main : Build (Ref Text)
main = pure page
```

The signature is optional. The CLI publishes a single reference as `default`,
preserving the original identity and any named output selection. `pure page`
does not read the file or allocate a producer. Use `store (load page)` instead
to persist a copy. `load page` alone has type `Build Text`: it does not
implicitly create an artifact.

For several outputs, return a record from the same computation:

```haskell
!{ page : Ref Text = "article" }
main = {
  copy <- store (load page);
  pure { original = page, default = copy }
}
```

Here `main` has type `Build { original : Ref Text, default : Ref Text }`.
`--output original` selects the forwarded input. Record fields are ordinary
values, not implicit actions. Bind jobs explicitly with `<-` or use
[`B.collect`](#select-or-collect-named-jobs) for independent jobs.

Declare external inputs in `!{ ... }`. The quoted key is required unless the
import explicitly uses `Maybe`, as in `page : Maybe (Ref Text) = "article"`.
For [source keys](docs/usage.md#import-a-nix-package), explicit overrides
can also use local names. Construction commands require `main : Build a`.
They neither apply a function to the manifest nor lift a bare result into
`Build`. Pure values still work with `check` and `eval`.

For computed export names, return `Exports` with a list of
`ExportRef key ref`, `ExportDrv key drv`
or `ExportStore key store`. Keys must be plain text, unique and valid manifest
keys. Use `pure` to return an ordinary record of identities from `Build`.

## Derivation records

Import `Drv` from `Std.Build` to describe a recipe. A record can be edited
and reused before it is turned into a producer. For example:

```haskell
!{ { Drv, derive, file } = "Std/Build.nk", P = "Std/Path.nk",
   tools : Ref (P.Path P.Store P.Directory) = "bash" }

greeting : Text -> Drv
greeting = shell => {
  name = "greeting", system = "x86_64-linux", builder = shell,
  args = ["-c", "echo hello > $out"],
}

main = {
  root <- load tools;
  spec = greeting (P.render (P.bin root "bash"));
  derive file (override spec { name = "hello" })
}
```

`derive file` returns `Build (Ref (P.Path P.Store P.File))`. The CLI can
forward the producer; `load` on this reference gives a path to its `out`.
For multiple outputs, `Std.Producer.derive layout spec` allocates one producer
with the output names from `layout`. Bind the result as `origin`, then use
`Producer.views origin` to get the ordinary record of checked selections.
Both helpers accept `B.withEnv vars spec`; `B.derive` also accepts a `sha256`
field with or without an environment. Editing a
recipe cannot forge an identity or change an already created reference.

`B.Drv` describes a recipe. Import `Object.ProducerRef` from `Std/Object.nk`
for a whole producer and `Object.StoreRef` for a selected or direct artifact.
Use `Object.select producer "dev"` to choose an output. `Object.asArtifact r`
forgets the reader of a `Ref a` without reading it: this selects `out` for a
product and preserves an existing direct or named selection.
See the [greeting example](examples/compat/main.nk) and the
[identity design](docs/DERIVATIONS.md) for how dependencies follow the
final fields of a recipe.

## Execution contract

| Form | Meaning |
| --- | --- |
| `a` | An ordinary checked value, including functions and structured data |
| `Build a` | A computation describing how to obtain an `a` |
| `Ref a` | A persistent identity with a checked interpretation, not its contents |
| `B.Drv` | A checked recipe record, not a registered producer |
| `Object.StoreRef` | A direct artifact or selected output identity |
| `Object.ProducerRef` | A producer identity, possibly with several outputs |
| `Objects` | The named interchange collection of `Store` and `Drv` identities |
| `Producer contract` | A checked logical product layout projected from one `Drv` |
| `Job contract` | A suspended package construction, not yet published |

`Build` does not imply a derivation, process, fresh environment, persistent
result or dynamic graph. A `bind` continuation may use its argument to
choose even the shape of the remaining construction. `both` instead declares
two independent branches, not a promise about order or parallelism. Failure
has no result to pass to dependent work. Independent work is not rolled back.
An unknown value delays the dependent closure, not unrelated producers.
The same rules apply to ordinary reduction, the text specializer and general
native execution. Specialization must not change returned bytes, failure,
selected output, dependency context or explicit persistence boundaries.

## Execution boundaries

- `pure` allocates no producer. `bind (pure x) k` applies the checked
  closure immediately. Failure skips the continuation. [Std.Build](Std/Build.nk)
  supplies `map`, `apply`, `then`, `sequence`, `traverse`, `forEach`, `both` and `collect`.
  `both` is an alias for `independent`. Given `Build a` and `Build b`, it
  returns `Build { first : a, second : b }`. You can use a record pattern or
  project either field. Selecting one field does not cancel the other request.
- `readText` and `readBytes` describe reads of immutable files. A pending
  `bind` retains its checked function and captures. `graph` and `inspect`
  show the known frontier, the generator's captures and any producers
  already allocated. They do not guess runtime export names.
- `B.persist codec job`, `B.persistBytes job` and raw text `store job` each allocate a separate
  producer. `refStore` forwards its `out` selection without reading it.
  `load` reads that selection and applies the reference's decoder. Copying a
  reference does not create another producer. There is no implicit serializer in `Std.Build`. `Std.Persist` provides one checked `persist` operation with explicit dictionaries: plain jobs use a canonical `Plain a` codec, while `Job row` uses its `Persistent` instance to publish one declared producer. Use `Persist.using codec` when a representation needs to be chosen explicitly. Unsupported references, functions and closures do not acquire a serializer.
- Checking and evaluation use symbolic input shapes. They do not query Nix,
  open artifacts, execute staged IO or invoke `rustc`. `add` registers the
  reachable builders and derivations without realizing them. `build` submits
  one realization request for the selected export. Neither requires Nix
  language evaluation or a client-side loop over intermediate results.

## Authoring a construction

Start with a pure function. `decorate = s => "module: ${s}"` accepts plain or
contextual text. A `Store` is different from the text *in* a file. Given a
typed import `source : Ref Text = "source"`, `load source` describes a `Build Text`.
`bind (load source) (s => pure (decorate s))` maps the function over
that computation. `B.map decorate (load source)` is the short form.
The equivalent block is `{ s <- load source; pure (decorate s) }`.
A function that itself returns `Build` goes directly after `bind`, or at the
end of the block without another `pure`. See [scoped dictionaries](docs/language.md#scoped-computational-dictionaries)
for how the checker selects `bind`.

### Which inputs cross a read?

```haskell
!{ Object = "Std/Object.nk", source : Ref Text = "source", compiler : Object.ProducerRef = "compiler" }
main = {
  _ <- load source;
  pure { default = compiler, alias = compiler }
}
```

This generator takes `source` and
`compiler` once each. Writing `cc = compiler;` before the read and using
`cc` afterwards gives the same generator. A named output such as `dev`
keeps its selection. A lock entry that isn't imported doesn't enter the
program or its graph. An imported binding is part of the graph's input set,
but only the dependencies of the continuation cross the read.

Suppose `source` and `compiler` are imported as `Object.ProducerRef`, and the job starts
with `key <- readText (output source "dev")`. The first dependency is
`source^dev`. The [closure compiler](crates/eval/src/residual/lexical.rs)
tracks which additional identities the rest of the job needs:

| Use after the read | Additional producers captured |
|---|---|
| `output source "dev"` | None; reuses `source^dev` |
| `output source "out"` or `output source key` | `source`, without demanding another output up front |
| `compiler` | `compiler` |

A literal `output` can reuse a selection that the job already needs, even
in another arm of `independent`. Both the producer and the output name must
match. For example, a job can read an index from `tool^dev`, then read the
member it names from the same directory. Only the directory crosses the
read; choosing a member at runtime does not require a request for another
output. An output mentioned only in an untaken branch stays undemanded.

The provider can put `headers = d => output d "dev"` in a separate
[source package](docs/usage.md#share-source-packages). Using `V.headers cc`
both for the read and afterwards gives the same generator as writing
`output cc "dev"` twice. The compiler follows checked forwarding calls
and aliases, not just the signature. The same holds for `Object.select cc "dev"`
and a helper returning that `Object.StoreRef`. Naming the reference before the
read does not change the generator. A different reader with the same result
type is not interchangeable. The compiler cannot predict a selection made
by a runtime callback. The provider's source still belongs
in `naktam.sources` even when a refactor leaves the generator unchanged.

For a returned record such as `pure { default = V.headers cc }`, naming
the field's `Store` type `Artifact` in the provider also leaves the generator
unchanged. The checker verifies the whole record. During native compilation,
the generator and inferred workers skip the type arguments that the record
constructor already ignores at runtime. Renaming `default` or changing the
selected output still matters: the consumer sees both the label and the
value. Direct calls also skip verified erased arguments, such as the proof
in `transport` and the type parameters of `independent`. An ordinary
implicit argument can still select an output and remains live.

### Independent results

When neither computation depends on the other, `B.both` lets a single
matching lambda name the two results locally:

```haskell
!{ B = "Std/Build.nk" }
main = bind (B.both (pure 20) (pure 22)) (\{
  { first, second } => pure (first + second);
})
-- 42
```

### Select or collect named jobs

Keep a record of `Build` values when different consumers need different
subsets. Select a field before binding to request just that job. Use
`B.collect` when the continuation needs *all* the jobs independently:

```haskell
!{ Object = "Std/Object.nk", B = "Std/Build.nk", tool : Object.ProducerRef = "tool" }
main = {
  jobs = { tool = B.pure tool, name = readText (output tool "dev") };
  values <- B.collect jobs;
  pure (Exports [B.exportDrv values.name values.tool])
}
```

Here `values` has type `{ name : Text, tool : Object.ProducerRef }`. The export name is
unknown until the `dev` read completes. Replacing the last two lines with
`tool <- jobs.tool; pure { default = tool }` forwards the input immediately.
Projecting `values.tool` *after* collection would still request the read.
Like `both`, collection is not a promise of parallel execution, caching or
persistence. A failed job fails the collection.

When the names themselves are discovered, use [Std.Task](Std/Task.nk) to
group a nonempty list of jobs. For example, given a first filename, the
remaining names and a `snapshot : Text -> Build a` function:

```haskell
plan = Task.parallelBy (name => name) first rest;
stages <- Task.sequence (Task.map snapshot plan);
pure (Task.flatten stages)
```

Distinct names form one independent group. Duplicate names fall back to
serial stages. `Task.serial (listCons first rest)` always uses separate
stages. Both preserve result order; neither chooses what `snapshot` stores.

### Bytes, local files and commands

[Std.Bytes](Std/Bytes.nk) has an ordinary `Bytes` type with `empty`, `length`,
`append`, `slice offset count` (zero based, clipped), `encodeUtf8`, and
`toOctets`. `fromOctets` returns `Nothing` for values outside 0–255 and
`decodeUtf8` returns `Nothing` for malformed UTF-8. Use `F.readBytes` for a
`Build X.Bytes`, `X.persist` for raw bytes or `B.persist Codec.binary` for
framed data. The existing `readBytes`, `B.persistBytes` and `Codec.bytes`
list interfaces are still available. Neither encoding nor decoding plain
bytes transports a store context. Pass paths as contextual text instead.

To [snapshot a file](tests/build/snapshot.nk), choose which side of the
read to persist. `X.persist (X.read source)` gives the job the original
input. With `data <- X.read source; saved <- X.persist (pure data);` the
generator reads the input first. Equal bytes from different sources can
then share the same writer. Publish `source` separately if the consumer
also needs provenance. Neither form reads the file during graph inspection.

To [read inside a directory](tests/build/member.nk), pass the directory's
`Store` and a nonempty list of relative names, not a rendered path:

```haskell
bytes <- X.readMember (output tool "dev") ["include", "data.bin"];
saved <- X.persist (pure bytes);
```

`X.readMember` (also `F.readMember`) returns `Build X.Bytes`. Its graph
shows a `ReadMember` request on `dev`, not a producer for `data.bin`.
Names must be context-free [path components](Std/Path.nk): no empty names,
`.` or `..`, slash or NUL. At realization the root and intermediate entries
must be directories and the leaf a regular file. Symlinks are not followed.
Reading an available tree needs no generator restart. [Two independent
reads of a new tree](tests/build/member-tree.nk) share one request for its
output. A change anywhere in the tree invalidates the
read. Persisting **after** the read allows unchanged bytes to share a writer.

A workspace supplies a platform, search path and [permissions](Std/Permission.nk).
This project imports a file and checks it with a declared `test` executable.
Only the file and tool installation are inputs. A workspace doing just file
operations needs no tools at all.

```haskell
!{ Object = "Std/Object.nk", B = "Std/Build.nk", F = "Std/File.nk", P = "Std/Path.nk",
   Cmd = "Std/Process.nk", T = "Std/Platform.nk", Perm = "Std/Permission.nk",
   tools : Object.StoreRef = "tools", source : Object.StoreRef = "source" }

main = {
  env = B.environment Perm.build (T.Linux T.X86_64) "";
  file = P.file P.work "input with spaces";
  check = Cmd.command (P.bin (P.artifact (refStore tools)) "test") ["-s", P.render file];
  r <- B.workspace env "checked" P.Directory (w => {
    _ <- F.importFile w (P.artifact (refStore source)) file;
    _ <- Cmd.execute w check [];
    F.install w file (P.file P.output "payload")
  });
  pure { default = refStore r }
}
```

- `w : B.Workspace caps` is the capability for this invocation. `P.Work`
  paths are relative descriptions, not handles to a host directory. `P.Store`
  is immutable. `P.Output` resolves to the declared `out`. Operations on
  writable paths reject traversal and existing symlink components. Permissions
  check the construction interface, not arbitrary programs; isolation still
  requires the Nix sandbox.
- Writes and `Cmd.execute` have result `Build B.Unit`. `B.then write check`
  runs both in order even though the check ignores the first result. A local
  binding alone requests no execution. Reusing a description twice in a
  sequence runs it twice; sharing a bound value does not repeat the action.
  Nonzero exit stops dependent actions. `B.forEach f xs` discards results;
  `B.traverse` retains them. Independent work may be serialized.
- `Cmd.capture w cmd bindings` and `F.readLocal w file` return ordinary
  `Build X.Bytes`. The [greeting example](examples/workspace.nk) transforms
  captured stdout before publication. Bindings use `Cmd.Set key value`;
  `B.withBindings env defaults` sets process defaults. Arguments and bindings
  retain store contexts and never pass through a shell unless the declared
  command itself is a shell.
- `B.workspaceBytes env name body` publishes the callback's bytes as a
  `Ref X.Bytes`. [Two-stage discovery](tests/build/effects.nk) loads that
  reference before another workspace. A live workspace cannot be nested,
  persisted as a closure, or suspended to discover new producer dependencies.
  Publish local state first. Unknown continuations in `inspect` are marked
  as such, never executed to complete the report.

### Choosing a persistent result

`B.workspace env name kind body` checks the final filesystem kind in the
builder and returns a typed `Ref (Path Store kind)`. `B.publish spec job`
attaches an interface to an independent `Build Object.ProducerRef` without wrapping its
output in a codec or adding another producer. `B.constructOutputs` declares
multiple outputs on a single producer. `B.select spec d key` returns `Build (Ref a)` for a
specific selection, even `out`. `B.selectRef` is its pure counterpart. `B.provided spec s` adapts an existing
`Object.StoreRef`. Examples of specs are `B.file`, `B.executable`, `B.directory` and
`C.objectSpec target lang mode`. Declaring a provider's ABI, language or
relocation mode is an assertion, not a filesystem or binary inspection.

`load` on a product returns its interface on the original identity; it does
not read a directory or executable into memory. `load` on encoded data
instead needs bytes. Use `refStore` to pass the selected artifact, and
`B.exportRef key r` to export an independent producer as a `Drv` or forward
a selected/direct `Store` unchanged. `B.exportDrv key product.drv` always
exports the whole producer. Manifests carry identities, not the
provider's type declarations. See [the product fixture](tests/build/products.nk)
and [consumer test](crates/xtask/src/integration/objects.rs).

### Sharing a typed interface between projects

Share a small, checked Naktam module alongside the ordinary manifest.
[Std.Interface](Std/Interface.nk) connects each manifest key to a reference
type and a reader. For example, [Library.nk](examples/modules/Library.nk) declares:

```haskell
shared = C.sharedSpec host C.C
headers = I.artifact "headers" B.file
runtime = I.artifact "runtime" shared
```

`I.export runtime library` checks that `library` is a
`Ref (C.SharedLibrary host C.C)` and produces a single `ObjectEntry`.
`I.get Lib.runtime inputs` checks for a `Store` under that key and returns
the same reference type. Extra manifest entries are fine. Neither operation
copies a file, allocates a producer, or reads bytes. `I.export` always
exports `refStore`, including `^out` for a `ProductRef`; use `B.exportDrv`
and `Producer.assume` instead to exchange a whole derivation.

At the entry boundary, import the exact artifacts used by the client. For
example, `runtime : Maybe (Ref a) = "runtime"` requires a checked artifact
reader for `a` and makes absence explicit. Only direct artifacts and selected
outputs qualify; a malformed binding cannot trigger a fallback. See
[artifact imports](docs/language.md#artifact-imports).

Wide manifests can be forwarded by one typed consumer. The [offline
regression](crates/cli/tests/backends.rs) checks 1,024 imports, including a
producer, a direct store and distinct named outputs. It reverses publication
order and checks each symbolic identity without Nix or any graph nodes:

```sh
cargo test --locked --release -p naktam-cli --test backends -- wide_typed_imports
cargo build --locked --release -p naktam-cli
cargo xtask import-scale --sizes 512 1024 2048 4096 --runs 3
```

The compiler shares checked product projections instead of copying the
complete layout per slot. Replay, executable export and evaluation walk
the resulting sequence of local bindings iteratively. This is independent
of the number of names a *dynamic* `Exports` value can publish.

The [timing comparison](crates/xtask/src/bench/mod.rs) holds the manifest and
export count fixed. Its control forwards one input repeatedly, then the
wide consumer forwards a different named output for every key. It times
the complete `graph` command and checks all identities outside the timer.
Neither run requires Nix. Times are informational, not test thresholds.

Local Linux release medians in seconds (three runs). Both versions already
share product projections. The second also avoids repeated binder scans
and tracks visible dictionary candidates as the lexical scope changes.

| Exports | Wide before | Wide after | One import after |
| ---: | ---: | ---: | ---: |
| 512 | 0.475 | 0.283 | 0.090 |
| 1,024 | 1.538 | 0.535 | 0.105 |
| 2,048 | 5.538 | 1.054 | 0.127 |
| 4,096 | 24.704 | 2.257 | 0.175 |

In a local Linux release run, `naktam graph` forwarding `n` explicit
`O.StoreRef` imports from a manifest (one `ExportRef` per key, empty
`PATH`) peaked at 1,740 MiB for 128 keys before sharing, versus 25 MiB
after. The same program used 121 MiB at 1,024 keys and 238 MiB at 2,048.
These are process high-water marks, not budgets. The [staging test](crates/cli/tests/review.rs)
also checks that sharing does not pull unrelated fields into a deferred
job, whether a product branch is suspended or already evaluated.

Use `I.get` on a record of raw identities when the field is required by the
type. For a computed `Objects` value (not an implicit lock argument to `main`),
a helper can instead use the same ports:

```haskell
select : Objects -> Build Objects
select = inputs => {
  lib <- I.require runtime inputs;
  dev <- I.optional headers inputs;
  extra = (\{ Nothing => []; Just file => [I.export headers file]; }) dev;
  pure (Exports (listCons (I.export runtime lib) extra))
}
```

For a `Port key ref`, `I.optional` returns `Build (Maybe ref)` and
`I.require` returns `Build ref`. They examine the entries in the supplied
`Objects` value, not the filesystem. Only a missing key gives `Nothing`;
`require` fails on absence. Both fail if the queried key is repeated or
holds a bare `Drv` instead of a `Store`. These are `Build` failures, not
record type errors. A hit keeps the original selection and reader without
loading the artifact. Lookup itself creates no producer.

For data, one declaration chooses both writer and reader. For example,
[Index.nk](tests/build/Index.nk) exports:

```haskell
{ index = I.stored "index" (I.Framed (C.list C.text)) }
```

The [writer](tests/build/typed.nk) calls `I.persist Index.index job` and exports
the result with `I.export Index.index`. The consumer calls
`I.load (I.get Index.index p)` to obtain a `List Text`. Forwarding alone needs
no decoding. See [raw and framed text](docs/computation.md#same-value-different-files)
for a runnable comparison.

| Declaration | Reference accepted by `I.export` and returned by `I.get` |
| --- | --- |
| `I.artifact key view` or `I.data key codec` | `Ref a` (view or decoder only) |
| `I.stored key I.RawText` | `I.Saved Text I.RawText` |
| `I.stored key I.RawBytes` | `I.Saved X.Bytes I.RawBytes` |
| `I.stored key (I.Framed codec)` | `I.Saved a (I.Framed codec)` |

`I.reference` forgets the format to interoperate with existing `Ref` APIs.
There is no inverse for an arbitrary `Ref a`. Use `I.data` for an existing
reference when its encoding is already known by convention. The type checker
compares framed codecs by definitional equality, not just their tags or a
guess that two different implementations encode the same bytes.

**Trust boundary:** both projects must use the agreed declaration. Verification
checks their uses against it, not the provenance or contents of a manifest.
Use a new key such as `index.v2` for an incompatible change. Reusing the same
key for two unrelated declarations cannot be detected from a lock alone.
`I.load` checks framed data against its codec; an artifact's layout,
language and ABI remain provider assumptions. An external Nix project can supply the
same keys as direct store inputs or named selections without an adapter build.

### Compiling and linking

When several packages choose compiler settings, keep independent choices
in distinct fields until the recipe prepares the command. For example:

```haskell
!{ C = "Std/C.nk", D = "Std/Defaults.nk", L = "Std/List.nk", P = "Std/Path.nk" }
defaults = { optimization = C.O3, stackProtection = C.DriverStack }
optimize = { optimization = C.O2 }
protect = { stackProtection = C.StackAll }
settings = D.apply defaults (merge optimize protect)
flags = C.codegenFlags settings.optimization settings.stackProtection
options = (dirs : List (P.Path P.Store P.Directory)) =>
  override C.defaults { flags = L.append flags (C.includeFlags dirs) }
main = (options []).flags
-- ["-O2", "-fstack-protector-all"]
```

`DriverStack` adds no switch, leaving the driver or wrapper policy in effect.
`StackStrong` and `StackAll` request explicit protection. `merge` rejects two
owners of `optimization`. It does not interpret raw strings in `C.Options.flags`.

Include directories and link libraries, in contrast, are ordered lists. Use
`L.append` to give one group precedence, not `merge`. `C.includeFlags` emits
one `-I` argument per store directory. It preserves repeated directories,
spaces and named output selections. Pass libraries separately to the link;
they are not compilation inputs.

#### Contributions from dependencies

A provider can return one `C.Dependency target` with three fields: `includes`
(store directories), `definitions` (`C.Definition` values) and `libraries`
(`C.Library target` values). The caller chooses which contributions to use:

```haskell
!{ C = "Std/C.nk", T = "Std/Platform.nk" }
host = T.Linux T.X86_64
math : C.Dependency host
math = { includes = [], definitions = [C.Define "USE_MATH"], libraries = [C.math host] }
config = C.dependencies C.defaults [math]
main = config.options.flags
-- []: the macro is in config.options.definitions and -lm is a link argument.
```

Pass `config.options` to the C or C++ driver and `config.libraries` to the
link. `C.dependencies` appends include flags and definitions after the
caller's own flags and definitions, respectively. All three lists preserve
order and repetitions. It does not resolve conflicting macro definitions or
verify a library's ABI. A provider can restrict which combinations are
available by exposing constructors that require the appropriate typed inputs.

#### Compiling and linking objects

[Std.C](Std/C.nk) checks the target, language and relocation mode separately.
`C.gcc` describes a native x86-64 Linux toolchain. `C.ccAt` and `C.cxxAt`
accept distinct execution and target platforms, an immutable executable
(including one obtained with `load`) and typed options. `C.search` adapts
a search-path frontend. `C.compileLocal w` runs the command in `w` and returns
a typed local object. Use `C.localPath` in the same workspace.
`C.publishLocal env name job` can publish that object with its
original indices, as in the [mixed local and generated source test](tests/build/local.nk).
`C.compileStored` and `C.compileStoredPIC` use the same command
construction with an independent destination.

For a single-object executable, run the command returned by
`C.localLinkCommand driver obj libs` with `Process.execute` in the same
workspace as `C.compileLocal`, using the same driver. This writes the executable
to the output without publishing the object. Alternatively,
`C.linkStored driver name obj libs` links a stored object with an immutable
driver and returns a new executable reference. Both
check that the object matches the driver's target and language, and that each
library matches the target. The link reuses the driver executable, not its
compile flags. Pass libraries in link order.

For a program with separately compiled implementations, use
`C.linkStoredObjects driver name first rest libs`. The required `first`
object rules out an empty link. Each object in `rest` must match its target,
language and relocation mode. The linker sees `first`, then `rest` in order,
then the output arguments and libraries. No object is copied or read by the
evaluator. `C.linkStored driver name first libs` is the case with `rest = []`.

`C.linkShared` accepts only matching persistent PIC objects, never reading
the object bytes.
`C.sharedCommand` checks the same nonempty list and returns the command
without publishing it, so a workspace can link directly into its `out`.

When an archive and a shared library should reuse **one group** of C objects,
use [Std.Library](Std/Library.nk). `Lib.compileStored env name prepare objects`
runs `prepare` in the compilation workspace, compiles the nonempty `objects`
and persists their relative paths in a single directory. `Lib.sources objects`
lists the source paths for staging. The result `Lib.Stored target mode` keeps
the target and relocation mode with the ordered file list. `Lib.archiveStored`
and `Lib.sharedStored` return commands for later workspaces, not publications.
The shared command requires `C.PIC`; a version script must be available in
the linking workspace. Use `Lib.Dual` instead if both links are local to
one workspace and the objects need no identity of their own.

```haskell
!{ Object = "Std/Object.nk", B = "Std/Build.nk", C = "Std/C.nk",
   compiler : Object.StoreRef = "cc", sources : Object.StoreRef = "sources" }
main = {
  cc = C.gcc compiler;
  compile = name => bind (C.source C.C sources name) (C.compileStoredPIC cc);
  bind (B.traverse compile ["A", "B", "C"]) (objects =>
    bind (C.linkShared cc "modules" objects) (lib => pure { default = refStore lib }))
}
```

[Static](examples/modules/static.nk) and [discovered](examples/modules/main.nk)
names feed one [project](examples/modules/Modules.nk) as `Build (List Text)`:
`pure names` or `bind (readText modules) Modules.parse`. Both persist and
load a typed index and export it alongside the objects and library. For a
closed, pure byte payload the evaluator can reuse the encoded octets on
read, without skipping the decoder or replacing the index producer. A
captured or discovered list keeps a deferred read frontier. Module stems are nonempty ASCII letters. The list
accepts one optional final newline, not duplicate or empty lines.

A directory is **one input**. `C.selectSource` can explicitly extract a file
as its own product, but extraction still depends on the directory identity.
Use `C.sourceFile` with [separate file inputs](examples/modules/files.nk)
for fine-grained changes. `C.generated` accepts a published file reference.
All three routes retain the language; a standalone file need not have a
suffix in the store.

## Data formats

| Interface | Representation | Reader |
| --- | --- | --- |
| `store : Build Text -> Build (Ref Text)` | `Text/utf8-v1`, raw UTF-8 without an added BOM or newline | `readText` or `load (TextRef source)` |
| `B.persistBytes` | `Bytes/raw-v1`, raw file, including NULs | `load` or `readBytes`, returning `List Nat` |
| `B.persist codec` | Versioned data file for `codec : C.Codec a` | `load` or `load (B.reference codec source)` |

```haskell
!{ B = "Std/Build.nk", C = "Std/Codec.nk", source : Ref Text = "source" }
main = {
  strings = C.list C.text;
  values = B.map (s => ["copy: ", s]) (load source);
  join = xs => foldList (x => y => "${x}${y}") "" xs;
  bind (B.persist strings values) (r =>
    bind (store (B.map join (load r))) (s =>
      pure { default = refStore s, data = refStore r }))
}
```

[Std.Codec](Std/Codec.nk) defines the envelope and its validation in
checked code. A frame writes each octet followed by `1`, then a final `0`.
The envelope has exactly two frames: `[78,75,1]` (NK, version 1) followed
by the schema tag **within the first frame**, then the payload. Tags are
`[1]` for UTF-8, `2` prepended to an element tag for a list of frames,
`[3]` for bytes and `[4]` for minimal little-endian naturals (empty zero).
The standard readers reject wrong versions or schemas, bad framing,
trailing data, invalid UTF-8 and noncanonical naturals. Writes reject
non-octets; `utf8Bytes` rejects contextual text. User codecs supply a tag,
encoder and `Maybe` decoder. Their round-trip laws are the author's
responsibility. File contents cannot create `Store` or `Drv` identities.

`unframe` folds right with a private constructor for each decoder state.
The current frame and the list of finished frames are separate values, so
decoding does not retain a chain of delayed record projections. In native
continuations `listCons` shares its tail, including packed input bytes. A
head/tail match can inspect that prefix directly; a full fold materializes
the sequence in order. The runtime drops unshared prefixes iteratively.
None of this changes the envelope or specializes a particular user codec.

Try the [raw text example](examples/persist.nk) or [typed chain](tests/build/typed.nk):

```sh
naktam graph examples/persist.nk source=store:/nix/store/symbolic
printf 'hello\n' > source.txt
src=$(nix store add source.txt)
naktam build examples/persist.nk source=store:"$src"
cat result  # copy: source: hello
naktam build tests/build/typed.nk source=store:"$src"
cat result  # loaded: hello
```

## Native execution

The [text specializer](crates/eval/src/persist.rs) emits freestanding
Cranelift ELF for reads, UTF-8 validation and concatenation. The
[general compiler](crates/eval/src/residual.rs) converts replayed closures
and captured values to native functions with explicit environments. It
uses the checked host masks, constructor layouts and recursion schedules.
Runtime-dependent matches, structural recursion, higher-order functions,
records, lists, byte operations and arbitrary-precision `Nat` arithmetic
run in the builder. There is no source parser or Naktam interpreter in it.

The [continuation backend](crates/native/src/continuation.rs) targets Linux
x86-64. [Building Naktam](crates/eval/build.rs) links the runtime once using
static libc (`NK_STATIC` points to its library directory in the development
shell). At registration Cranelift emits machine code and the [internal ELF
linker](crates/native/src/elf.rs) installs it and read-only data in that
runtime. The CLI registers the resulting executable directly. No project
source, compiler, external linker, `ldd`, interpreter or shared library is
required by that executable. Commands requested by the program and the
Nix RPC client for dynamic generators remain explicit dependencies.

For low-level word programs known before realization, `Std.Machine.compile`
is pure. `M.publish name program` returns `Build (Ref (P.Path P.Store
P.Executable))`. Use `B.exportRef` to export the producer, or `load` the
reference to use its executable path in another construction. The producer
writes the exact image as an executable file; it never invokes that image.
The program's argument list is literal launch metadata, not builder arguments
or part of the ELF. Publication checks arity and rejects NULs and store
references in that list. Pass contextual arguments at the consuming command
instead. `native` can extract the `default` producer or its `out` selection
from the current construction, not an arbitrary imported store object.
OS argument and environment size limits still apply.

### Continuation ABI v1

- The image is a little-endian static PIE. The runtime owns process startup,
  stack, TLS, writable state, panic reporting and exit. The linker replaces
  two reserved loads: code at relative `0x1000000` (RX) and data at
  `0x10000000` (R). No load is writable and executable. The first data
  word stores the product tag in its low byte (exports, text, bytes,
  workspace or explicit worker, numbered from zero) and fixed argv count above it.
  Explicit workers take variable argv and a `naktamLabels` count. Inferred
  workers use product tag 5, a `naktamCaptureShape` layout, framed plain data
  and separate contextual argv entries. Command workers use tag 6 and
  variable argv. Each command starts with `argc:envc`, followed by that
  many arguments (including the executable) and environment bindings.
  The final command captures stdout; entries zero and one in this worker
  are the checked receive and finish adapters. The remaining header contains
  64-bit code offsets indexed by function ID. Entry zero constructs the job
  or, for the data workers, the function that accepts the decoded arguments.
  Literal offsets point to a 64-bit byte length followed by raw bytes.
- [Generated functions](crates/eval/src/residual.rs) take a borrowed environment
  pointer and helper-table pointer in the System V ABI, returning one owned
  64-bit handle. The [helper table](crates/native/src/abi.rs) uses four
  64-bit arguments (unused slots zero) and one result. Calls use table
  offsets; unexpected machine relocations fail compilation. No Rust enum,
  closure, slice or trait-object layout crosses the boundary.
- The [bridge](crates/eval/src/residual/bridge.rs) owns non-moving boxed
  roots. Each temporary handle has one consumer. Shared records, environments,
  thunks, list tails and closures retain their payloads by reference counting.
  Closures carry a function ID, captured binder map, parameter ID and discard
  mask. A thunk memoizes the forced value, not the execution of a job.
  Constructor names are tags; explicit-slot masks and recursive-child
  positions come from replay. Naturals use a small word or canonical
  little-endian base-256 digits. A fatal runtime error exits nonzero.
- A contextual string pairs text with typed artifact identities. Captures
  are deduplicated argv slots with producer/selection metadata; static local
  operations have their argument and environment ranges compiled into code.
  The cache key covers the target and ABI, runtime image, backend source,
  dependency lock and reachable program, not concrete contextual argv values.

### Dynamic data workers

`P.worker f labels inputs` describes a `P.Worker a`, where `P` is
`Std.Persist` and `f : List Text -> List Store -> Build a`. `P.persist`
returns `Build (Ref a)` using the same `Plain a` codec as a plain value.
Keep small, context-free text parameters in `labels` and immutable
dependencies in `inputs`. Labels are hex-encoded UTF-8 argv entries; OS
argument limits apply. Store arguments retain their named dependency edges.

In a deferred export continuation, a fully applied call with a top-level
worker and a closed codec dictionary can compile into a separate native
image. Registration supplies that image to the generator; the generator
creates child derivations with concrete arguments. Only the child runs the
function and encodes its result. Worker functions may read their explicit
inputs. Functions with local captures, nested construction effects or
implicit artifact captures use the [checked definition](crates/verify/src/worker.nk)
instead, as do ordinary static calls. This fallback uses `persistBytes`;
it does not promise to skip computation during dynamic replay.

### Inferred data workers

The [inferred document example](examples/documents/inferred.nk) uses ordinary
`P.persist (D.render doc)` and `P.persist (book names inputs)`. In deferred
exports, fully applied top-level and local functions, let-bound jobs and
inline `Build` expressions can become independently registered workers.
The [closure example](examples/documents/closures.nk) puts both functions
inside discovery. No extra keyword or explicit argument list is required.

[Closure conversion](crates/eval/src/residual/infer/closure.rs) follows the
checked semicolon bindings reachable from the job. It compiles local helpers
into the worker and rebuilds their lazy bindings there. Only data crosses the
process boundary. The compiler gets parameter types from replayed signatures,
checked ascriptions and `bind` arguments. Repeated uses of a captured local
share a slot. A direct initial read can take a selected `Store` from discovery;
selection inside a branch or dependent on a worker parameter is not lifted.

Arguments and captured data may be `Text`, `Nat`, `Bool`, `Store` or lists
of those types. A function argument can also be a linear record when every
field is directly projected through canonical Build sequencing, reads and
text concatenation.

[Selective capture](crates/eval/src/residual/infer/projection.rs) can instead
pass just one field of a record argument. An initial `B.traverse` can take
one column of a list of records, including through a let-bound job or
`B.map`. For example, `B.traverse (item => load item.page) saved` needs only
the ordered `.page` values. The generator applies the original projection
using `Std.List.map`; the worker receives the field in place of each record.
Repeated projections in the callback share that value. The remaining fields
stay available in discovery without becoming worker inputs. Conditional
projections, nested projections, partial selections of multiple fields and
passing the whole row to an opaque consumer retain the checked fallback.

For `Ref a`, the [reader analysis](crates/eval/src/residual/infer/provenance.rs)
must also recover the original codec. A bind from `P.persist` with a known
dictionary, `B.persist` or an explicit `B.reference` can supply this evidence.
The compiler traces the selected field or traversal result back through
checked bindings and calls, including a selector passed as a function
argument. It checks both arms of a Boolean match without running its test.
An explicit `failBuild` supplies no reference. Every successful origin must
use the same closed wire function and structurally equal arguments. If a
parameter matters, all reachable uses of its function must supply that
argument. An escaping function, different codecs, an unsupported origin or
exhausting the analysis budget keeps the checked fallback.

Discovery passes the selected stores in order, not the selector or its
environment. The worker restores `DataRef` values using the checked reader
and leaves reads and validation to `load`. It never chooses a default codec
from `a`. Raw `TextRef` and artifact views do not qualify. Worker compilation
uses the original checked bodies of lazy globals, so forcing a helper earlier
in discovery does not change the worker image.

`I.persist port job` from `Std.Interface` also participates in worker inference
when its format is closed. Checked library adapters provide the exact writer
and reconstruct `Saved a format` results. A `Saved` capture carries its reader
in its checked format index, so it can cross as one selected Store, a list of
Stores or an existing single-field projection. This includes imported values
and raw text and binary formats. The adapters restore `TextRef` for raw text,
preserving its UTF-8 failure behavior. Reads remain inside the worker.

See the [interface document project](examples/documents/interface.nk) and its
[separate consumer](examples/documents/consume.nk). Their shared declaration
fixes the expected representation. It supplies no proof of imported file
contents. Codecs may contain bound function parameters. Formats with free
runtime variables retain the checked fallback.

Checked forwarding helpers can preserve the same worker boundary. The
[wrapper analysis](crates/eval/src/residual/infer/wrapper.rs) follows fully
applied top-level, imported and lexical helpers, including aliases and acyclic
alias chains, until it reaches `P.persist` or `I.persist`. It forwards the
original caller's job into the existing worker analysis. It never serializes
a `Build` value or evaluates a wrapper to discover effects.

A parameter must be forwarded as a whole argument. Other arguments must be
closed or belong to a local helper's lexical scope. A helper can forward a
port with its implicit type and format arguments. Branches, sequencing,
runtime callbacks and constructed expressions involving formal parameters
keep checked execution. Cycles stop forwarding analysis. Static persistence keeps
its existing behavior. `inspect` adds the helper chain to the persistence
site, for example `persist: book (via Persistence.save)`.

The [wrapped document project](examples/documents/wrapped.nk) imports an
ordinary [persistence helper](examples/documents/Persistence.nk). The document
suite compares all its exported identities with the direct interface variant
for every edit and selection case.

`P.plain` and `P.using` with closed arguments keep the supplied codec's
encoder and decoder, including custom codecs. Other dictionaries, opaque
function values obtained from a bind, helpers outside the compiled
continuation, unsupported captures and jobs requiring graph RPC retain
ordinary checked persistence. That fallback may compute during generator
replay. Passing a bare value with `P.persist (pure x)` still uses the writer;
static persistence is unchanged.

Captured plain data is framed and hex encoded. Stores and contextual text
remain separate argv entries so Nix can rewrite selected-output placeholders.
Embedded NULs in text are represented by explicit framing. Argument-size
limits still apply. The capture layout is an internal ABI distinct from the
versioned result codec. Realizing the manifest target runs discovery and
registers selected workers. Realizing a worker executes its computation.

`naktam inspect` shows the [persistence decisions](docs/computation.md#inspect-the-persistence-decisions)
made while compiling a deferred generator. These include inferred and
explicit data workers, payload writers and the reason for a checked fallback.
Capture types are shown before lowering references to stores. Site names and
diagnostics belong to neither the native images nor the derivation recipes.
Static producers keep their existing graph entries and codec descriptions.

## Dynamic exports and selectors

Runtime graph construction requires a compatible store and Nix client
(tested with Nix 2.36.1), `ca-derivations`, `dynamic-derivations` and
`builder-rpc-v0`. A client upgrade alone cannot enable a remote daemon.
`NAKTAM_RPC_CLIENT` can specify the store-resident `…/bin/nix` used inside
the generator. Ordinary static projects and typed file pipelines do not
need builder RPC.

The [RPC builder](crates/eval/src/residual/graph.rs) registers separate
children, builds the JSON dependency tree from typed references and uses
Nix downstream placeholders for unknown output paths. When a read needs an
unavailable output, `bind` stops before its dependent continuation, but
`independent` also steps the sibling. One new generator requests all the
outputs discovered in this pass. Repeated requests for the same selection
share an edge; `dev` and `out` of the same producer remain distinct. In the
[batch example](tests/build/batch.nk), two text reads and a byte read need
one resumption. Loading the newly stored combination needs a second one.

The native prefix runs again with the additional resolved inputs. It never
opens a newly registered `.drv` or asks the host to resume evaluation.
Only **descriptions** and pure computation are replayed: writes and processes
belong to child derivations. A resumed read uses the resolved identity from
its wait list. A builder failure or an explicit rebuild is not covered by
this replay guarantee.

A `workspaceBytes` callback with zero or more `run` actions followed by
one terminal `capture` can avoid replay. The compiler uses the same
[command worker](crates/eval/src/residual/commands.rs) for static jobs and
for jobs described after an artifact read. A generator follows only pure
returns, binds and the successful, empty result of `run`. It never runs a
command or guesses the result of `capture`. At that point the only remaining
continuations must be the two closed Std adapters for receiving the bytes
and publishing their octets. Their checked code runs in the worker. A failed
command stops the worker before any later command or publication.

The worker receives the command arguments, environment bindings and search
path with their original artifact contexts. Discovery inputs used only to
choose commands are not dependencies of that worker. If a callback instead
inspects stdout, writes a file, or contains another unsupported action, the
generator retains the entire callback. See the [paired cases](tests/build/late-workspace.nk).

A general workspace callback replays the producers described before it, in order.
If an earlier branch is blocked, it could still insert producers into that
sequence. The generator postpones scheduling the workspace until that prefix
is known. In particular, grouping reads does not make independent workspace
effects run concurrently or cause them to run again on each resumption.

An export generator without workspace effects can capture a previously
described, non-generating data producer by its `.drv` instead of demanding
its selected output. The continuation restores the selection; a later
`load` requests that output only if needed. Initial reads still take their
outputs directly. Local data producers remain eager in generators that
describe workspaces. See the [document
example](docs/computation.md#choose-the-boundary) for dynamic selection
among independently reusable computations.

When a generator constructs recipes or workspaces, an imported `Store` selection outside
the initial read frontier can also travel by identity. `graph` shows this as
`Deferred { input, name }`; `inspect` labels it a deferred selection. The
generator depends on the root `.drv` and receives metadata for **only** the
checked selection. A recipe using that selection gets the full dependency,
including any recursive output chain. An unused selection need not build.
This does not make the pin optional or defer validation of its producer.

If discovery later reads the selection, it requests the contents in a
resumption. The [late import test](tests/build/late-import.nk) reads the same
file it passes to a recipe. Both an imported `dev` output and a recursive
`out^out` selection take one resumption. Direct store inputs and initial reads
keep their existing edges. A general workspace that needs replay takes all
deferred import selections as dependencies of the **child**, so their paths
are resolved before the first local effect. Bare producer references are not
requests for `out`.

For ordinary recipes with only direct store inputs the generator registers
input-addressed outputs, just like static registration. In particular the
same source and compiler produce the same compilation `.drv` in the two
examples. A generator cannot inspect newly submitted producer records to
calculate dependent hashes. It uses floating outputs for dependent recipes
and RPC payloads; compare link inputs and behavior, not link identities,
across backends.

RPC payloads use a [standalone writer](crates/eval/src/residual/writer.rs)
built alongside the runtime. Generators and their resumptions declare this
executable as an input. The writer needs the payload and any contextual
edges, not the generator's program. Reusing its output does not imply that
the generator skipped the pure computation of the payload.

Plain text, bytes and manifests travel as hex in the derivation. The store
delivers it to the writer through `passAsFile`, not `argv`. Splitting the
arguments was insufficient: the [binary regression](crates/xtask/src/store/modules.rs) uses
1,179,648 bytes, or 2,359,296 hex characters before argument overhead.
This is **not streaming**. The generator keeps a binary read packed until a
list operation needs individual elements, but still holds the file and
constructs the full derivation JSON. Contextual text stays in arguments for
path substitution and remains subject to OS argument limits.

- `add` on a deferred collection returns a `manifest` target. Realizing
  it produces the actual sorted object manifest, **not** the artifacts it
  names. Use this for interchange of the original producer identities.
- `add --output NAME` registers just a selector. `build --output NAME`
  realizes one selector (`default` if omitted). Nix requires the submitted
  `.drv` to have the statically declared name, so the selector builds a
  symlink to the real output rather than renaming the producer. A selected
  `Store` keeps its named edge. A deferred collection reports invalid names,
  duplicates and missing outputs at realization with the same diagnostics as
  static selection. A missing output lists the available names in sorted order.
  An empty collection can publish a manifest but has no selectable output.
- Recursive selectors use v3 manifests, e.g.
  `drv:/nix/store/…-naktam-exports.drv.drv^out^out`. All but the last
  selection produce derivations. Only the root and first selection can be
  inspected before realization. A downstream derivation can consume this
  `Store` directly. Static manifests still use v2; v1 is readable.

### Module-discovery acceptance project

[examples/modules/main.nk](examples/modules/main.nk) parses the unavailable
module list in Naktam, validates identifiers and duplicates, stores a typed
list, loads it, compiles each module independently and links a shared library.
The source directory and GCC wrapper are explicit store inputs.

```sh
cc=$(dirname "$(dirname "$(command -v gcc)")")  # Nix GCC wrapper root
sources=$(nix store add examples/modules/src)
# No experimental dynamic features needed for this variant:
naktam build examples/modules/static.nk cc=store:"$cc" sources=store:"$sources"
modules=$(nix store add examples/modules/modules.txt)
project() {
  cmd=$1; shift
  naktam "$cmd" examples/modules/main.nk cc=store:"$cc" \
    sources=store:"$sources" modules=store:"$modules" "$@"
}
project inspect
project build
project add --manifest targets.lock
printf '!{ Object = "Std/Object.nk", manifest : Object.StoreRef = "manifest" }\nmain = pure { manifest }\n' > manifest.nk
manifest=$(naktam build manifest.nk --inputs targets.lock --output manifest)
printf '!{ Object = "Std/Object.nk", object : Object.ProducerRef = "object-A" }\nmain = pure { default = object }\n' > object.nk
naktam build object.nk --inputs "$manifest"
```

### Library and client interchange

From the repository root in the x86-64 Linux development shell, pin the
three sources separately. `add` registers the provider and writes a manifest;
it forwards the client source and GCC unchanged because `--inputs` supplies
the entire input set. Neither is read from the host by the evaluator.

```sh
cargo build --locked -p naktam-cli
export PATH="$PWD/target/debug:$PATH"
dir=examples/modules
cc=$(dirname "$(dirname "$(command -v gcc)")")
shell=$(dirname "$(dirname "$(realpath "$(command -v bash)")")")
provide() {
  policy=$1; shift
  naktam add "$dir/$policy.nk" cc=store:"$cc" "$@" \
    a=store:"$(nix store add "$dir/src/A.c")" b=store:"$(nix store add "$dir/src/B.c")" \
    c=store:"$(nix store add "$dir/src/C.c")" client=store:"$(nix store add "$dir/client.c")" \
    --manifest "$policy.lock"
}
provide split shell=store:"$shell"
provide independent
for policy in split independent; do
  naktam inspect "$dir/client.nk" --inputs "$policy.lock"
  cat "$(naktam build "$dir/client.nk" --inputs "$policy.lock" --output run)"  # 198
done
```

`default` is the executable, `object` its compiled client object, and `run`
the captured stdout of a separate execution. See the [reuse comparison](docs/computation.md#does-splitting-the-header-prevent-recompilation)
for why the client object survives a library implementation edit in only
one layout.

## Software catalog

[pkgs/main.nk](pkgs/main.nk) exports 15 packages and aliases `default` to
`hello`. [Catalog.construct](pkgs/Catalog.nk) keeps typed [product records](pkgs/Product.nk)
until `Catalog.exports` projects their `drv` fields. See the [local, shared
and simultaneous zlib examples](docs/catalog.md#choose-the-scope-of-a-replacement)
for how plan updates differ from job selection. The [downstream client](examples/downstream/main.nk)
uses a separate source root. Run [`naktam diff pkgs pkgs/local.nk`](docs/usage.md#compare-two-constructions)
to review the affected exports without registering or realizing them.
Use [`naktam why pkgs/local.nk libpng zlib-custom`](docs/usage.md#explain-a-dependency)
to locate the reference in the consumer's commands.

`S.initial` publishes the checked tool manifest. `S.buildTool` extends the
typed search path first with bzip2, then patchelf. Both use the same
`prepare` function as `S.program` and `S.library`. The graph has
31 derivations: the tool environment, 15 source fetches and 15 workspaces.
The native images are store inputs, not additional materializer derivations.
`naktam inspect pkgs/tree.nk` shows the environment, seed dependencies,
structured operations and exports without realizing any of them. JSON
`graph` retains complete arguments and binding vectors. Its `bindings` map
locates `main` and directly referenced project definitions; these are source
references, not claims that a branch ran. `independent` groups
producers at equal dependency depths, not a command execution schedule.

## Verification

Run `cargo xtask help` from the workspace root. The [task runner](crates/xtask)
is a development-only Cargo package, not part of either installed binary.
Use `cargo test --locked --workspace` for Rust tests, including the
[elaboration and embedded Std regressions](crates/cli/tests/elaboration.rs).
Use `cargo xtask integration` for the CLI and Nix suites alone or
`cargo xtask test` for both. Neither workflow consults external mathematics
libraries. The Nix suites require a provisioned store.

The task runner and CLI test doubles are Rust programs. They don't look up
`bash` or `sh` on `PATH`. Tests for shell recipes and the Nixpkgs `stdenv`
adapter use explicit Nix inputs. Run `cargo xtask objects` to exercise just
the direct store protocol, without flake evaluation.

For a focused run, use `nix develop --command cargo xtask offline`.
These tasks need the Rust toolchain and static runtime dependencies,
not a Nix store. The CLI probes run with an empty `PATH`.

| Offline task | What it checks | Provisioned counterpart |
| --- | --- | --- |
| `cargo xtask test-staging` | Known list decoding, malformed payloads, capture boundaries and a deferred module index | `nix develop .#rpc --command cargo xtask test-dynamic` |
| `cargo xtask test-composition` | Named jobs, independent additions, output selection, compatible and incompatible catalog substitutions | `cargo xtask unified` and `cargo xtask libraries` |
| `cargo xtask test-frozen` | [Source snapshots](docs/usage.md#freeze-a-project), relocation, changed imports and bindings, two library versions and the public catalog interface | `cargo xtask unified` registers both downstream clients with frozen sources |
| `cargo xtask test-review` | `diff --all`, `why --dependents`, sharing, changed pins, executable contents, unresolved exports, scale-fixture shape and the offline [change-scope check](crates/xtask/src/review.rs) | `cargo xtask unified` checks reports against derivations and runtime references; `cargo xtask modules` checks static and discovered inputs |
| `cargo xtask test-projects` | Independent compression project roots, source composition, provider output selections and typed consumer contracts | `cargo xtask projects` registers the producers, checks runtime references and runs the client |
| `cargo xtask bench-review` | Median time and JSON size for 2,048-node diamond and wide graphs | Informational local performance measurement |

The separate [project fixture](examples/projects/README.md) demonstrates source, producer, selected-output and direct-store interchange.

The [composition fixtures](tests/composition) run through both the offline
and store-backed suites. Reordering independent jobs changes graph numbering
but not registered identities. Selecting `out` instead of `dev` changes the
reader and its copy, not the producer or an unrelated file. The store suite
also verifies the selected output in the actual derivation and reads back
`body` instead of `header`. Adding `about` must preserve all 16 catalog
exports, including the `default` alias.

- `cargo xtask verify` runs workspace, integration, object interchange, kernel,
  Lean cross-check and formatting gates. [The object suite](crates/xtask/src/integration/objects.rs)
  restricts Nix to direct store operations and tests imported typed files,
  malformed data and selected-output forwarding.
- `cargo xtask compiler-equivalence` compares checked programs with native execution
  without image caching. `cargo xtask native-independence` registers with only Nix
  on PATH, validates the ELF loads and dynamic tags, removes the project and
  runs the result with no tools on PATH.
- `cargo xtask unified` is the opt-in catalog gate with provisioned
  bootstrap inputs. It checks all 15 products from a forwarded manifest
  and checks installed files, propagation, substitution scope and absence
  of a runtime edge from libdeflate to either test-only zlib provider.
- `cargo xtask test-dynamic` runs the [nested and RPC probes](crates/xtask/src/dynamic.rs),
  [module suite](crates/xtask/src/store/modules.rs) and [document reuse matrix](crates/xtask/src/store/documents.rs) on a provisioned
  Linux x86-64 runner. With a prepopulated **private** store, set
  `NAKTAM_TEST_STORE` to its root. Otherwise the suite copies the GCC,
  Bash and Nix client closures to a temporary private store.
- The Nix 2.36.1 private-store run linked A/B/C and then A/C. The suite
  checked exported symbols, reused A/C derivation identities, changed index
  and link identities, static compilation parity, separate-file invalidation,
  effect replay, recursive manifest consumption, malformed input,
  a generated `dev` read and nested persistence. The older 2.35.6 daemon
  passed the single-level probe but rejected the deeper path; it is not the
  runner for the language acceptance project.

For a memory-bounded local run on a systemd host with user cgroups, start
inside the provisioned development shell and use, for example:

```sh
systemd-run --user --scope -p MemoryMax=4G -p MemorySwapMax=0 \
  env CARGO_BUILD_JOBS=2 RUST_TEST_THREADS=1 LEAN_NUM_THREADS=2 cargo xtask verify
```

This limits the command and its descendants, not a separate system Nix
daemon. Use `command -v` for provisioned compilers and tools; avoid shell
wildcards over the store, which can exhaust memory before a command runs.


## Typed producers and unified persistence

`Std.Producer` builds a contract using checked `fields`, ordinary records,
`Member` and `Requires` evidence. The contract associates logical fields with
declared physical output names. `Producer.assume layout drv` is the explicit
trust boundary for an imported derivation: field types and selected names are
checked, but the provider's ABI and realized files are not proven. Projecting
several fields applies one layout function to the same `Drv`; it does not
allocate producers. Independent `Store` references remain independent inputs.

`Std.Persist` adds `persist` over the checked dictionary
`Persistent result job`. `Plain a` selects a codec for `Build a`; `Job row`
selects the artifact-publishing instance. `pure`/`bind` remain computation
operations and do not publish anything. Persisting is the independent identity
boundary; `load` still reads a realized persistent value, whereas forwarding a
reference preserves its selected store identity. A custom codec uses
`Persist.using codec`. The `Plain` list adapter composes only when its element
representation is available; `List Nat` means a list of naturals, not raw
bytes. Use `Std.Bytes.Bytes` or explicitly select the legacy octet-list codec.

The existing `Std.Build.persist codec`, `Std.Build.publish` and package APIs
remain compatibility paths. `Stdenv.programJob` and `Stdenv.libraryJob` expose
construction descriptions alongside the compatibility wrappers that persist
them. Static and dynamically discovered module names both flow through the
same `Modules.project` function in `examples/modules`; the binding of names is
not itself a producer boundary.
