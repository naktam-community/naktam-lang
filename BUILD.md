# Build: constructing and realizing objects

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
  supplies `map`, `apply`, `then`, `sequence`, `traverse` and `both`.
  `both` preserves independent value dependencies.
- `readText` and `readBytes` describe reads of immutable files. A pending
  `bind` retains its checked function and captures. `graph` and `inspect`
  show the known frontier, the generator's captures and any producers
  already allocated. They do not guess runtime export names.
- `store`, `B.storeBytes` and `B.storeWith` each allocate a separate
  producer. `refStore` forwards its `out` selection without reading it.
  `load` reads that selection and applies the reference's decoder. Copying a
  reference does not create another producer.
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
A function that itself returns `Build` goes directly after `bind`.

### Bytes, local files and commands

[Std.Bytes](Std/Bytes.nk) has an ordinary `Bytes` type with `empty`, `length`,
`append`, `slice offset count` (zero based, clipped), `encodeUtf8`, and
`toOctets`. `fromOctets` returns `None` for values outside 0–255 and
`decodeUtf8` returns `None` for malformed UTF-8. Use `F.readBytes` for a
`Build X.Bytes`, `X.persist` for raw bytes or `B.storeWith Codec.binary` for
framed data. The existing `readBytes`, `B.storeBytes` and `Codec.bytes`
list interfaces are still available. Neither encoding nor decoding plain
bytes transports a store context. Pass paths as contextual text instead.

A workspace groups operations with the same execution platform, tools and
[permissions](Std/Permission.nk). For example, this project consumes three
**direct Store** inputs: a Bash installation, coreutils and a file. It
produces one directory. No temporary file gets a store identity.

```haskell
!{ B = "Std/Build.nk", F = "Std/File.nk", P = "Std/Path.nk",
   Cmd = "Std/Process.nk", T = "Std/Platform.nk", Perm = "Std/Permission.nk" }

main = p => {
  caps = Perm.build;
  tools = P.artifact p.tools;
  env = B.environment caps (T.Linux T.X86_64) (P.bin (P.artifact p.shell) "bash") tools "";
  file = P.file P.work "input with spaces";
  check = Cmd.command (P.bin tools "test") ["-s", P.render file];
  steps = [F.importFile caps (P.artifact p.source) file,
           Cmd.execute caps check [],
           F.directory caps P.output,
           F.install caps file (P.file P.output "payload")];
  bind (B.product env "checked" P.Directory steps) (r => pure { default = refStore r })
}
```

- `P.Store` paths are immutable. `P.Work` is relative to this builder's
  working directory. `P.Output` resolves against its declared `out`.
  `P.Search` tools use the supplied search path. Tool paths, environment
  values, arguments and textual writes retain their contextual edges.
- File writes and `Cmd.execute` return `Build (B.Step caps)`. **Include the
  steps in the construction**; computing a step and discarding it does not
  run it. `B.construct` sequences them in one producer. The explicit Bash
  and coreutils installations implement a fixed launcher. It passes argv
  and `Cmd.Set` bindings as data, never evaluates argument text, and stops
  on nonzero status. A shell script requires an explicit shell command.
  The scope checks allowed operations, not the internals of arbitrary
  executables. Nix provides the sandbox. Template rewrites are for text;
  binary writes use octets, not shell strings. OS argv size limits apply.
- `Cmd.capture env name prefix cmd bindings` runs a list of already described
  local steps and the command together. It reads the successful stdout
  product as ordinary `Build Bytes`. A later computation that needs this
  value can depend on it without rerunning the command. See the [two-stage
  example](tests/build/effects.nk). This is an explicit value boundary,
  not an implicit new producer for every local step.

### Choosing a persistent result

`B.product env name kind steps` checks the final filesystem kind in the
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
a selected/direct `Store` unchanged. Manifests carry identities, not the
provider's type declarations. See [the product fixture](tests/build/products.nk)
and [consumer test](tests/objects.sh).

### Compiling and linking

[Std.C](Std/C.nk) checks the target, language and relocation mode separately.
`C.gcc` describes a native x86-64 Linux toolchain. `C.ccAt` and `C.cxxAt`
accept distinct execution and target platforms, an immutable executable
(including one obtained with `load`) and typed options. `C.search` adapts
a search-path frontend. `C.compileLocal` produces a local object with a
`localPath` and `localStep`; put that step in the same workspace as its
consumers. `C.publishLocal` can instead publish that object with its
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
names feed one [application](examples/modules/Modules.nk). Both export the
index, objects and library. Only the discovered list needs to be loaded
from its typed index. Module stems are nonempty ASCII letters. The list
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
| `B.storeBytes` | `Bytes/raw-v1`, raw file, including NULs | `readBytes`, returning `List Nat` |
| `B.storeWith codec` | Versioned data file for `codec : C.Codec a` | `load` or `load (B.reference codec source)` |

```haskell
!{ B = "Std/Build.nk", C = "Std/Codec.nk" }
main = p => {
  strings = C.list C.text;
  values = B.map (s => ["copy: ", s]) (readText p.source);
  join = xs => foldList (x => y => "${x}${y}") "" xs;
  bind (B.storeWith strings values) (r =>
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
encoder and `Option` decoder. Their round-trip laws are the author's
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

General builders target Linux x86-64. [Registration](crates/nix/src/native.rs)
uses a Nix-provisioned Rust toolchain (edition 2024), linker and `ldd` and
registers the executable and its runtime library roots. The packaged CLI
supplies these tools. Building the registered derivation does not invoke
Rust. The separate `Std.Machine` image generator remains a **staging**
operation: its code must be known before realization, not computed from
unavailable files. Large arguments and dynamically generated payloads
are subject to the builder's OS argument and environment limits.

## Dynamic exports and selectors

Runtime graph construction requires a compatible store and Nix client
(tested with Nix 2.36.0), `ca-derivations`, `dynamic-derivations` and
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

## Catalog and compatibility

[pkgs/unified.nk](pkgs/unified.nk) uses `S.program` and `S.library` for tree,
zlib, libpng, libdeflate, libogg and libvorbis. From the repository root
with the catalog pins provisioned, run `naktam graph pkgs/unified.nk` or
`naktam build pkgs/unified.nk --output libpng`. The 19-node graph has two
legacy seed images but no per-package images for these six constructions.
The same typed plans include headers, linkage, feature probes, checks,
test-only dependencies and propagated interfaces. `Std.Operation` retains
closed software steps for inspection. The new path interprets them as Build
operations and serializes local batches in one workspace; `Std.Action.legacy`
interprets the same data for the original staging path. A batch permits,
but does not require, concurrent execution.

### Low-level staging

`Task.sequence` preserves barriers and pairs independent batch members.
`IO.scheduleBuild` and `IO.compileBuild` preserve the effect index and the
closed `Unit` result required for staging. `native` accepts a closed, pure
`Build` of a machine program; it never executes a pending computation.
The [full catalog](pkgs/main.nk) composes typed `Build` results via
`Catalog.construct`. Its `constructNative` and `constructLibrary` adapters
lift the existing image-based constructions with `pure`; no round trip
through a `Build` of staged IO is needed. The original [entry](pkgs/base.nk),
staged IO and package APIs remain available. Both entries produce the **same 46-node
graph** for 15 packages; selected builds still avoid unrelated images.

## Verification

- `make verify` runs workspace, integration, object interchange, kernel,
  Lean cross-check and formatting gates. [The object suite](tests/objects.sh)
  restricts Nix to direct store operations and tests imported typed files,
  malformed data and selected-output forwarding.
- `python3 tests/unified.py` is the opt-in catalog gate with provisioned
  bootstrap inputs. It realizes the six products from a forwarded manifest
  and checks installed files, propagation and absence of a runtime edge
  from libdeflate to its test-only zlib dependency.
- `make test-dynamic` runs the [nested and RPC probes](tests/dynamic.py)
  and [language acceptance suite](tests/modules.py) on a provisioned
  Linux x86-64 runner. With a prepopulated **private** store, set
  `NAKTAM_TEST_STORE` to its root. Otherwise the suite copies the GCC,
  Bash, coreutils, Nix and builder runtime closures to a temporary private store.
- The Nix 2.36.0 private-store run linked A/B/C and then A/C. The suite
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
