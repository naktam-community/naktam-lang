# Build: constructing and realizing objects

Start with [computation and explicit persistence](docs/computation.md) for
a document pipeline that compares different persistence boundaries.

A construction program has the interface `Objects -> Build Objects`.
`Build a` describes how to obtain a value. `Ref a` identifies a stored
artifact with a checked interpretation. Neither is a path string.

```haskell
main : Objects -> Build Objects
main = pure
```

This forwards the exact input identities, including selected outputs. The
explicit adapter presents `Exports (List ObjectEntry)` in sorted key order.
Entries are `ExportDrv key drv` or `ExportStore key store`. Computed keys
must be plain text, unique and valid manifest keys. Inferred input records,
`Packages` and non-monadic results remain supported. A legacy result is
equivalent to `pure` of that result. No new syntax is needed.

## Execution contract

| Form | Meaning |
| --- | --- |
| `a` | An ordinary checked value, including functions and structured data |
| `Build a` | A computation describing how to obtain an `a` |
| `Ref a` | A persistent identity with a checked interpretation, not its contents |
| `Store` | An immutable external artifact, direct or a selected output |
| `Drv` | An external construction, possibly with several outputs |
| `B.Recipe` | An inspectable specification, not a registered producer |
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
  supplies `map`, `apply`, `then`, `sequence`, `traverse`, `forEach` and `both`.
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
store input `p.source`, `readText p.source` describes a `Build Text`.
`bind (readText p.source) (s => pure (decorate s))` maps the function over
that computation. `B.map decorate (readText p.source)` is the short form.
The equivalent block is `{ s <- readText p.source; pure (decorate s) }`.
A function that itself returns `Build` goes directly after `bind`, or at the
end of the block without another `pure`. See [scoped dictionaries](docs/language.md#scoped-computational-dictionaries)
for how the checker selects `bind`.

When neither computation depends on the other, `B.both` lets a single
matching lambda name the two results locally:

```haskell
!{ B = "Std/Build.nk" }
main = bind (B.both (pure 20) (pure 22)) (\{
  { first, second } => pure (first + second);
})
-- 42
```

### Bytes, local files and commands

[Std.Bytes](Std/Bytes.nk) has an ordinary `Bytes` type with `empty`, `length`,
`append`, `slice offset count` (zero based, clipped), `encodeUtf8`, and
`toOctets`. `fromOctets` returns `Nothing` for values outside 0–255 and
`decodeUtf8` returns `Nothing` for malformed UTF-8. Use `F.readBytes` for a
`Build X.Bytes`, `X.persist` for raw bytes or `B.persist Codec.binary` for
framed data. The existing `readBytes`, `B.persistBytes` and `Codec.bytes`
list interfaces are still available. Neither encoding nor decoding plain
bytes transports a store context. Pass paths as contextual text instead.

A workspace supplies a platform, search path and [permissions](Std/Permission.nk).
This project imports a file and checks it with a declared `test` executable.
Only the file and tool installation are inputs. A workspace doing just file
operations needs no tools at all.

```haskell
!{ B = "Std/Build.nk", F = "Std/File.nk", P = "Std/Path.nk",
   Cmd = "Std/Process.nk", T = "Std/Platform.nk", Perm = "Std/Permission.nk" }

main = p => {
  env = B.environment Perm.build (T.Linux T.X86_64) "";
  file = P.file P.work "input with spaces";
  check = Cmd.command (P.bin (P.artifact p.tools) "test") ["-s", P.render file];
  r <- B.workspace env "checked" P.Directory (w => {
    _ <- F.importFile w (P.artifact p.source) file;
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
attaches an interface to an independent `Build Drv` without wrapping its
output in a codec or adding another producer. `B.constructOutputs` declares
multiple outputs on a single producer. `B.select spec d key` preserves a
specific selection, even `out`. `B.provided spec s` adapts an existing
`Store`. Examples of specs are `B.file`, `B.executable`, `B.directory` and
`C.objectSpec target lang mode`. Declaring a provider's ABI, language or
relocation mode is an assertion, not a filesystem or binary inspection.

`load` on a product returns its interface on the original identity; it does
not read a directory or executable into memory. `load` on encoded data
instead needs bytes. Use `refStore` to pass the selected artifact, and
`B.exportRef key r` to export an independent producer as a `Drv` or forward
a selected/direct `Store` unchanged. `B.exportDrv key product.drv` always
exports the whole producer. Manifests carry identities, not the
provider's type declarations. See [the product fixture](tests/build/products.nk)
and [consumer test](tests/objects.sh).

### Compiling and linking

[Std.C](Std/C.nk) checks the target, language and relocation mode separately.
`C.gcc` describes a native x86-64 Linux toolchain. `C.ccAt` and `C.cxxAt`
accept distinct execution and target platforms, an immutable executable
(including one obtained with `load`) and typed options. `C.search` adapts
a search-path frontend. `C.compileLocal w` runs the command in `w` and returns
a typed local object. Use `C.localPath` in the same workspace.
`C.publishLocal env name job` can publish that object with its
original indices, as in the [mixed local and generated source test](tests/build/local.nk).
`C.compileStored` and `C.compileStoredPIC` use the same command
construction with an independent destination. `C.linkShared` accepts only
matching persistent PIC objects, never reading the object bytes.

```haskell
!{ B = "Std/Build.nk", C = "Std/C.nk" }
main = p => {
  cc = C.gcc p.cc;
  compile = name => bind (C.source C.C p.sources name) (C.compileStoredPIC cc);
  bind (B.traverse compile ["A", "B", "C"]) (objects =>
    bind (C.linkShared cc "modules" objects) (lib => pure { default = refStore lib }))
}
```

[Static](examples/modules/static.nk) and [discovered](examples/modules/main.nk)
names feed one [project](examples/modules/Modules.nk) as `Build (List Text)`:
`pure names` or `bind (readText p.modules) Modules.parse`. Both persist and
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
!{ B = "Std/Build.nk", C = "Std/Codec.nk" }
main = p => {
  strings = C.list C.text;
  values = B.map (s => ["copy: ", s]) (readText p.source);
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
  word stores the product tag in its low byte (exports, text, bytes or
  workspace, numbered from zero) and argv count above it. Next come 64-bit
  code offsets indexed by function ID. Entry zero constructs the job.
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

## Dynamic exports and selectors

Runtime graph construction requires a compatible store and Nix client
(tested with Nix 2.36.1), `ca-derivations`, `dynamic-derivations` and
`builder-rpc-v0`. A client upgrade alone cannot enable a remote daemon.
`NAKTAM_RPC_CLIENT` can specify the store-resident `…/bin/nix` used inside
the generator. Ordinary static projects and typed file pipelines do not
need builder RPC.

The [RPC builder](crates/eval/src/residual/graph.rs) registers separate
children, builds the JSON dependency tree from typed references and uses
Nix downstream placeholders for unknown output paths. When a continuation
needs bytes from a new child, it submits another generator with that edge.
The native prefix runs again with the additional resolved input. It never
opens a newly registered `.drv` or asks the host to resume evaluation.
Only **descriptions** and pure computation are replayed: writes and processes
belong to child derivations. A resumed read uses the resolved identity from
its wait list. A builder failure or an explicit rebuild is not covered by
this replay guarantee.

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

- `add` on a deferred collection returns a `manifest` target. Realizing
  it produces the actual sorted object manifest, **not** the artifacts it
  names. Use this for interchange of the original producer identities.
- `add --output NAME` registers just a selector. `build --output NAME`
  realizes one selector (`default` if omitted). Nix requires the submitted
  `.drv` to have the statically declared name, so the selector builds a
  symlink to the real output rather than renaming the producer. A selected
  `Store` keeps its named edge. Unknown or duplicate keys fail on realization.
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
printf 'main : Objects -> Build Objects\nmain = pure\n' > forward.nk
manifest=$(naktam build forward.nk --inputs targets.lock --output manifest)
naktam build forward.nk --inputs "$manifest" --output object-A
```

## Software catalog

[pkgs/main.nk](pkgs/main.nk) exports 15 packages and aliases `default` to
`hello`. [Catalog.construct](pkgs/Catalog.nk) keeps typed [product records](pkgs/Product.nk)
until the entry point projects their `drv` fields. `S.initial` publishes the checked tool manifest. `S.buildTool`
extends the typed search path first with bzip2, then patchelf. Both use
the same `produce` function as `S.program` and `S.library`. The graph has
31 derivations: the tool environment, 15 source fetches and 15 workspaces.
The native images are store inputs, not additional materializer derivations.
`naktam inspect pkgs/tree.nk` shows the environment, seed dependencies,
structured operations and exports without realizing any of them. JSON
`graph` retains complete arguments and binding vectors. Its `bindings` map
locates `main` and directly referenced project definitions; these are source
references, not claims that a branch ran. `independent` groups
producers at equal dependency depths, not a command execution schedule.

## Verification

- `make verify` runs workspace, integration, object interchange, kernel,
  Lean cross-check and formatting gates. [The object suite](tests/objects.sh)
  restricts Nix to direct store operations and tests imported typed files,
  malformed data and selected-output forwarding.
- `make compiler-equivalence` compares checked programs with native execution
  without image caching. `make native-independence` registers with only Nix
  on PATH, validates the ELF loads and dynamic tags, removes the project and
  runs the result with no tools on PATH.
- `python3 tests/unified.py` is the opt-in catalog gate with provisioned
  bootstrap inputs. It checks all 15 products from a forwarded manifest
  and checks installed files, propagation and absence of a runtime edge
  from libdeflate to its test-only zlib dependency.
- `make test-dynamic` runs the [nested and RPC probes](tests/dynamic.py),
  [module suite](tests/modules.py) and [document reuse matrix](tests/documents.py) on a provisioned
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
  env CARGO_BUILD_JOBS=2 RUST_TEST_THREADS=1 LEAN_NUM_THREADS=2 make verify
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
selects the artifact-publishing instance. `Pure`/`bind` remain computation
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
