# Build: constructing and realizing objects

A construction program has the interface `Objects -> Build Objects`.
`Build a` describes how to obtain a value. `Ref a` identifies a stored
artifact with a checked reader. Neither is a path string.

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

## Files and typed data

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

## Staging and compatibility

`Task.sequence` preserves barriers and pairs independent batch members.
`IO.scheduleBuild` and `IO.compileBuild` preserve the effect index and the
closed `Unit` result required for staging. `native` accepts a closed, pure
`Build` of a machine program; it never executes a pending computation.
The [catalog entry](pkgs/main.nk) now composes typed `Build` results via
`Catalog.construct`, `Stdenv.constructNative`, `Stdenv.constructLibrary`
and `Runtime.prepareBuild`. The original [entry](pkgs/base.nk), staged IO
and package APIs remain available. Both entries produce the **same 46-node
graph** for 15 packages; selected builds still avoid unrelated images.

## Verification

- `make verify` runs workspace, integration, object interchange, kernel,
  Lean cross-check and formatting gates. [The object suite](tests/objects.sh)
  restricts Nix to direct store operations and tests imported typed files,
  malformed data and selected-output forwarding.
- `make test-dynamic` runs the [nested and RPC probes](tests/dynamic.py)
  and [language acceptance suite](tests/modules.py) on a provisioned
  Linux x86-64 runner. With a prepopulated **private** store, set
  `NAKTAM_TEST_STORE` to its root. Otherwise the suite copies the GCC,
  Nix and builder runtime closures to a temporary private store.
- The Nix 2.36.0 private-store run linked A/B/C and then A/C. The suite
  checked exported symbols, reused A/C derivation identities, changed index
  and link identities, recursive manifest consumption, malformed input,
  a generated `dev` read and nested persistence. The older 2.35.6 daemon
  passed the single-level probe but rejected the deeper path; it is not the
  runner for the language acceptance project.
