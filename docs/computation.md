# Computation and explicit persistence

Suppose you edit one page of a collection. Must the other pages be rendered
again? That depends on **what you chose to persist**, which inputs each
result needs, and how the store realizes those results.

[The document example](../examples/documents/Documents.nk) takes three
immutable UTF-8 files. It adds a title to each, builds a table of contents
and concatenates the pages. No document tools, shell or package environment
are inputs. Try it with symbolic files from the repository root:

```sh
naktam graph examples/documents/whole.nk a=store:/nix/store/a b=store:/nix/store/b c=store:/nix/store/c
naktam graph examples/documents/separate.nk a=store:/nix/store/a b=store:/nix/store/b c=store:/nix/store/c
```

Neither command opens the files. Look at `outputs` and follow each selected
`out` back to its producer and arguments. Node numbers are local to one graph.

## Four operations

| Expression | What it gives you |
| --- | --- |
| `index names` | An ordinary value, here the formatted table of contents |
| `body <- readText doc.source` | The result of a `Build Text`, bound for the rest of the block |
| `page <- P.persist (render doc)` | A `Ref Text` with an independently reusable identity |
| `text <- load page` | The result of interpreting that reference as `Text` |

`P` is [Std.Persist](../Std/Persist.nk). A `Build a` describes a computation;
`<-` sequences it, not necessarily now. A known `pure` result can feed its
continuation immediately. An unavailable file leaves a pending read. Neither
binding asks for a stored intermediate.

Compare two ways of obtaining a page:

```haskell
inline = doc => render doc

viaPage = doc => {
  page <- P.persist (render doc);
  load page
}
```

With a round-tripping codec, the two return the same text when both succeed.
Only the second gives you a page to export or load elsewhere. It introduces
encoding, a producer, a selected output and a decoder that can fail. It can
also move work to a different realization step. Sharing a local `body` is not
persistence. Sharing `page` between `load` and `B.exportRef` preserves the
same selection, without copying the producer or promising to memoize every
use of `load`.

## Same value, different files

A Unix tool expects plain text. A Naktam reader might instead expect an
envelope identifying the data format and schema. Both computations return
`Text`, so `Ref Text` alone cannot distinguish those files. When the format
matters, share a [declaration](../examples/representations/Fields.nk):

```haskell
!{ I = "Std/Interface.nk", C = "Std/Codec.nk" }

{
  raw = I.stored "raw" I.RawText,
  framed = I.stored "framed" (I.Framed C.text),
}
```

The [writer](../examples/representations/write.nk) uses the same computation
twice but chooses different representations:

```haskell
plain <- I.persist F.raw source;
encoded <- I.persist F.framed source;
pure (Exports [I.export F.raw plain, I.export F.framed encoded])
```

`I.export F.framed plain` fails during checking. The key is not part of
the saved value's type: another raw field can forward `plain` without a
copy. To **convert** it instead, write `I.persist F.framed (I.load plain)`.
That requests a new producer. Ordinary `store`, `P.persist` and `load` are
unchanged for programs that don't need this distinction.

```sh
dir=examples/representations
src=$(nix store add examples/modules/modules.txt)
naktam add "$dir/write.nk" source=store:"$src" --manifest formats.lock
naktam inspect "$dir/read.nk" --inputs formats.lock
cmp "$src" "$(naktam build "$dir/read.nk" --inputs formats.lock)"
```

The [reader](../examples/representations/read.nk) compares the decoded texts
and writes the result as plain UTF-8. The [interchange test](../tests/objects.sh)
also checks the actual bytes and forwards the two selections unchanged.
This identity guarantee concerns **forwarding**, not rewriting a job in
different source code. In a comparison with `store` and `B.persist C.text`,
the raw writer reused the same derivation while the framed writer had a
different native builder despite using the same wire format.

Investigation also found a narrower identity bug: an unused import changed
compiler-assigned local numbers in the framed builder. Those numbers are
now [renamed consistently](internals.md#local-names-in-residual-images)
before image generation. Tests compare both native bytes and registered
derivations for that case. The broader wrapper comparison still has a
different residual closure structure, so its two builders may differ.

The manifest contains identities, not proof of the file format. See
[typed interfaces](../BUILD.md#sharing-a-typed-interface-between-projects)
for how the two programs agree on a declaration and what they must trust.

## Choose the boundary

All eight entry points use the same `render`, `index` and `assemble`. A page
receives **one** source and its stable title, not a position or a directory.
A directory would have a single identity: editing B could change the input
of A even if the computation only used the `a.txt` suffix.

| Entry point | Known before reads | Deferred user results | Requested results for ABC |
| --- | --- | --- | ---: |
| [Whole](../examples/documents/whole.nk) | Collection | None | 1 |
| [Separate](../examples/documents/separate.nk) | Pages and collection | None | 4 |
| [Discovered](../examples/documents/discovered.nk) | Page producers, read description | Selection and collection | 4 |
| [Indexed](../examples/documents/indexed.nk) | Page producers, persist and read index | Selection and collection | 5 |
| [Dynamic](../examples/documents/dynamic.nk) | Worker code, read description | Construct selected page producers and collection | 4 |
| [Inferred](../examples/documents/inferred.nk) | Inferred worker code, read description | Construct selected page producers and collection | 4 |
| [Closures](../examples/documents/closures.nk) | Local worker code, read description | Capture each title and pass typed page references to the collection | 4 |
| [Projected](../examples/documents/projected.nk) | Worker code, read description | Pass only the `.page` column of the saved records to the collection | 4 |

**Whole** traverses `render` inside the collection job. **Separate** traverses
`renderOne` instead, exports each `document-A`-style name, then uses `load`
inside the collection job. Only the collection needs the order. Its `default`
output and the pages are framed [Codec.text](../Std/Codec.nk), not raw text
files. The graph shows the underlying byte producer. The persisted discovery
index uses `Codec.list Codec.text`, not the formatted table of contents.

**Discovered** and **indexed** take an additional `collection` file. Write
one to three distinct titles from `A`, `B`, `C` consecutively, optionally
followed by one LF. For example, `CA` selects C then A. Empty input, repeated
letters, unknown titles and stray whitespace fail at realization. The checked
program chooses from the supplied stores; the text never becomes a file path.
The possible pages are known, even though their selection and order are not:

```haskell
!{ Object = "Std/Object.nk", D = "Documents.nk",
   a : Object.StoreRef = "a", b : Object.StoreRef = "b", c : Object.StoreRef = "c", collection : Object.StoreRef = "collection" }

main = {
  pages <- D.candidates { a = refStore a, b = refStore b, c = refStore c };
  names <- D.discover (refStore collection);
  D.fromPages pages names []
}
```

`candidates` describes three independent `P.persist (render doc)` jobs
**before** the read. Each renderer takes just its own source. In `graph`,
the generator takes `Producer` edges, not three `Output` edges. Registering
the three descriptions does not request their results. `fromPages` passes
only the chosen references to the collection worker, in order. The indexed variant uses the index
output immediately, so that edge is still an `Output`. Neither generator
can promise export names until discovery succeeds.

### Construct only the jobs you discover

**Dynamic** uses the same `collection` input but has no page producers in
the initial graph. It reads the order first, then runs this binding for each
selected document:

```haskell
result <- P.persist (P.worker page [title] [doc.source]);
```

`page` is an ordinary top-level function of type `List Text -> List Store
-> Build Text`. It receives a title and one source, not the entire input
collection. The generator registers a separate job for each selected page.
It then passes those pages' **references**, not their contents, to assembly:

```haskell
collection <- P.persist (P.worker book names (L.map (item => refStore item.result) pages));
```

The book worker loads and decodes its inputs. Requesting just the manifest
does not render or assemble anything. Requesting the book lets Nix skip
already realized workers. See [worker eligibility](../BUILD.md#dynamic-data-workers).

The **inferred** strategy expresses the same boundaries directly.

```haskell
result <- P.persist (D.render doc);
collection <- P.persist (book names (L.map (item => refStore item.result) pages));
```

The compiler obtains the document's field layout and the book's ordered
argument layouts from replayed types. The page worker captures its document,
and the book worker captures names and selected page stores. Both preserve
the caller's result codec. Their computation runs when each producer is
realized. Manifest registration performs discovery and registers producers.

The **closures** strategy defines the renderer inside `save`. Its only
argument is the source. It gets the title from the enclosing function:

```haskell
render = source => D.render { title, source };
P.persist (render doc.source)
```

The page worker gets one `Store` and one `Text`. It never gets the order of
the book or the other documents. The local `book` function takes the typed
references directly and captures `names` from discovery:

```haskell
pages <- B.traverse save names;
book = inputs => {
  contents <- B.traverse load inputs;
  pure (D.assemble names contents)
};
collection <- P.persist (book pages);
```

There is no `refStore` conversion or second codec choice in this program.
The same `Ref Text` type could mean raw UTF-8 or data with a custom decoder.
Here every page comes from the same `P.persist` call, so the compiler can
put its reader in the book worker and pass just the ordered store selections.
Reordering the book changes assembly without changing any page job.

The **projected** strategy keeps `{ title, page }` together for export.
`save` returns this record after `page <- P.persist (D.render doc)`. The
collection and the export list use the same records differently:

```haskell
saved <- B.traverse save names;
pages = B.traverse (item => load item.page) saved;
book <- P.persist (B.map (D.assemble names) pages);
exports = L.map (item => B.exportRef "document-${item.title}" item.page) saved;
```

Discovery selects the `.page` column without loading it. The book worker
gets the same inputs as in **closures**: ordered page references and `names`.
It does not receive a second copy of the titles from `saved`. The export
code still sees both fields.

The compiler can also isolate inline jobs and local helpers defined within
the deferred continuation. It does not serialize arbitrary functions. When
it cannot recover a safe set of inputs, it keeps ordinary checked persistence,
which can compute during discovery. See [the supported subset](../BUILD.md#inferred-data-workers).

## Representation-aware workers

The [interface variant](../examples/documents/interface.nk) combines dynamic
selection with a shared representation declaration in
[Interface.nk](../examples/documents/Interface.nk). Its page and collection
results have type `I.Saved Text (I.Framed C.text)`.

```haskell
result <- I.persist (F.page title) (D.render doc);
```

The generator discovers titles, selects each source and registers independent
page workers. Each worker reads its own source and writes the declared
framed representation. The collection function accepts the saved values
directly and runs `B.traverse I.load pages` inside its worker. Only ordered
store selections and the discovered titles cross that boundary. The checked
adapters restore the representation carried by each `Saved` type.

The [consumer](../examples/documents/consume.nk) needs only its own program,
the shared interface module and an exported identity manifest.

```haskell
source = I.get F.book p;
result <- I.persist F.book (I.load source);
pure (Exports [I.export F.book result])
```

Its producer depends on the selected collection output. Other manifest
entries remain unselected. The manifest carries identities and the shared
declaration supplies the expected interpretation. Importing it does not
validate file contents. Malformed framed data fails when `I.load` runs.

The same worker path supports `RawText`, `RawBytes` and `Framed codec`.
Saved values can be captured individually, as lists, or through the existing
single-field record projections. A closed format can contain functions with
bound parameters. A format that captures runtime data, or an unsupported
computation, keeps the checked execution path. Ordinary static calls and bare
`pure` values retain their existing persistence behavior.

The [document suite](../tests/documents.py) runs this variant through the same
source edits, reordering, removal, restoration and formatting changes as the
other strategies. It also consumes each manifest from a separate directory,
checks that only the collection is a consumer dependency and verifies delayed
failure for a malformed imported value. The
[offline regression](../crates/cli/tests/build.rs) initially produced zero
worker images for a deferred `I.persist` computation. It now produces one.
The execution tests compare worker bytes with ordinary persistence, preserve
named output dependencies and custom decoders, and check NUL and non-UTF-8
binary octets without a Nix process. Text and binary worker images remain
unchanged when an unused module is imported.

## Persistence through ordinary library helpers

The [wrapped variant](../examples/documents/wrapped.nk) uses the same jobs and
ports as the interface variant, with an imported
[helper](../examples/documents/Persistence.nk) between them.

```haskell
save = field => job => I.persist field job
```

Its full checked signature forwards the port's key, value type and format.
Calling `S.save (F.page title) (D.render doc)` retains an independent page
worker. Collection assembly uses the same helper and retains its own worker.
The document suite requires the direct and wrapped variants to export
identical derivation selections through all source edits, selection changes
and formatting changes. The separate consumer remains unchanged.

Previously, a helper taking `Build Text` reached persistence with only a
runtime job parameter visible. Inspection reported `unsupported capture
type: Build Text`, and the generator used checked execution. The compiler
now follows checked forwarding calls and gives the existing worker planner
the caller's original computation. Argument references keep their original
lexical scopes. Binder identities from different definitions are kept
separate throughout this analysis.

Aliases, acyclic chains and local helpers are supported. A local helper may
also use its captured bindings. This is a conservative analysis of checked
code. It does not execute the helper or serialize a computation. A helper
that sequences actions, branches, invokes a runtime callback or constructs
new argument expressions involving its formal parameters keeps checked
execution. Each checked definition is visited at most once, so cycles terminate the
analysis. An underlying job that fails ordinary worker checks also keeps
checked execution.

The [offline regressions](../crates/cli/tests/build.rs) compare direct and
wrapped worker images and execute raw text, framed text and binary writers.
They preserve custom readers, repeated references, named dependencies and
loading failures. The [inspection tests](../crates/cli/tests/backends.rs) run
without Nix on `PATH` and require the helper chain and any worker rejection
to be reported.

## Inspect the persistence decisions

To see where work will run, supply symbolic inputs from the repository root.
The files do not have to exist:

```sh
set -- a=store:/nix/store/a b=store:/nix/store/b c=store:/nix/store/c collection=store:/nix/store/collection
naktam inspect examples/documents/closures.nk "$@"
```

The generator reports two compiled sites:

```text
  persist: book
    result: Ref Text
    execution: independent worker #0 (inferred)
    captures: List (Ref Text), List Text
    input reader: preserved
  persist: render
    result: Ref Text
    execution: independent worker #1 (inferred)
    captures: Store, Text
```

The numbers identify worker code within this generator, not execution order
or store identities. Discovery may use `render` once per selected page.
`inspect` cannot tell how many pages will be selected or which jobs will be
cache hits. `input reader: preserved` means the original decoder travels in
the worker code; inspection hasn't opened or validated the page files.

Run `naktam inspect examples/documents/projected.nk "$@"` to see the
selection in the collection worker:

```text
  persist: Std.Build.map
    result: Ref Text
    execution: independent worker #0 (inferred)
    captures: List (Ref Text) via .page, List Text
    input reader: preserved
```

`naktam inspect examples/documents/discovered.nk "$@"` reports the same
capture. Here `collect` obtains `page` through a function argument:

```haskell
save = title => {
  page <- get title;
  pure { title, page }
};
```

The caller supplies `select pages` as `get`. Every successful branch of
`select` returns a reference created by `renderOne` with the same codec.
The compiler can therefore preserve that reader without knowing which
titles discovery will select. The `failBuild` branch for an unknown title
still fails during discovery.

If one branch returned raw UTF-8 or a different codec, the type `Ref Text`
alone would not justify sharing a reader. In that case inspection reports:

```text
  persist: Std.Build.map
    result: Ref Text
    execution: checked fallback
    reason: cannot recover a closed reader for .page : Ref Text
```

The program is still valid. The generator may assemble the collection before
registering a writer for its bytes. In contrast, `payload writer (pure value)`
means the compiler recognized a bare value such as `P.persist (pure title)`
and didn't attempt to isolate a separate computation.

## Register and realize

With a compatible [dynamic store](../BUILD.md#dynamic-exports-and-selectors),
try the closure variant. These are explicit client operations, not steps in
the Naktam program:

```sh
cd examples/documents
set -- "a=store:$(nix store add a.txt)" "b=store:$(nix store add b.txt)" \
       "c=store:$(nix store add c.txt)" "collection=store:$(nix store add collection.txt)"
naktam inspect closures.nk "$@"
naktam add closures.nk "$@"
naktam build closures.nk "$@"
```

`add` registers a manifest target for a deferred project. Realizing that
target returns the actual named identities. `build` above requests the
collection directly, without a client loop over the index. For static
projects omit `collection`; `add` returns the identities directly.

## What was reused?

[tests/documents.py](../tests/documents.py) compares each variant with its
own ABC baseline, reusing one private store. It checks full `.drv` paths,
`^out` selections, realized paths, decoded values and Nix build events. It
also generates a consumer with explicit typed imports for each manifest and
checks that forwarding preserves every identity. Run `make test-dynamic` for
the full suite, or `python3 tests/documents.py` after building the debug CLI
on a [provisioned runner](../BUILD.md#verification). The log records the
actual identities, reused keys and staging builds for each case.

| Change | Reusable pages if separate | Other observations |
| --- | --- | --- |
| None | A, B, C | No builds |
| Edit B | A, C | B and collection change |
| Edit A | B, C | A and collection change |
| Reorder to CAB | A, B, C | Collection and persisted index change |
| Remove B | A, C | B is absent; collection and persisted index change |
| Restore ABC | A, B, C | Original collection and index also reused; no builds |
| Change collection heading | A, B, C | Only collection changes among user results |
| Change all page headings | None | All pages and collection change; index reused |

The whole strategy has no page outputs to reuse. It produces the same decoded
collection as the other strategies, but not the same producer. With separate
static pages the store can skip the render jobs themselves. The **discovered**
and **indexed** variants share page and collection identities with each other, but their
realization strategy is different:

- A renderer reads its source and produces the encoded page. Reusing that
  producer skips rendering. The private
  store test also supplies invalid UTF-8 for B: a cold AC build succeeds,
  but selecting B fails. The generator never needs B's contents for AC.
- This is **selection among known computations**. The generator registers an
  independent book worker after selection. It does not read pages or
  assemble the book. Persisting the index changes how discovery gets its
  input, not the book worker or its selected page dependencies.
- On Nix 2.36.1 a cold ABC manifest request needed two staging builds for
  each deferred variant: the generator and a manifest writer. **Indexed**
  also needs the index itself, a requested result. There are no per-page
  resumptions. Static variants needed no staging builds. These counts are
  observations, not a language guarantee.

The test checks that the book depends on exactly the selected page producers
and that the resolved builder receives their paths in order. Editing B runs
only B and the book among user jobs; reordering runs only the book.
In all nine cases **projected** and **inferred** shared the same page
producers. Only the way the collection consumes them differs.

Choose fewer boundaries when intermediates are cheap and only the collection
matters. Choose separate results when consumers need individual pages or
reuse justifies the extra serialization and store work.

## Another application: C modules

[The module example](../examples/modules/Modules.nk) substitutes compilation
for rendering and linking for assembly. It can likewise discover names or
use [independent source files](../examples/modules/files.nk). A package
`Producer` uses a checked contract to interpret named outputs of one `Drv`;
it need not serialize a directory as data. See [Build](../BUILD.md) for
artifact views, workspaces and explicit registration.

### Does splitting the header prevent recompilation?

Not by itself. The [client](../examples/modules/client.nk) compiles one C
file with `-include` and links the resulting object against a shared library.
The same client accepts either provider's manifest:

- [Split](../examples/modules/split.nk) persists one workspace. Its private
  contract maps `headers` to `dev` and
  `runtime` to `out` on the same `Drv`. GCC writes the shared object directly
  to `out`. A pinned Bash writes the header to `dev` from a positional
  argument, not interpolated shell code.
- [Independent](../examples/modules/independent.nk) generates the same header
  from just the module names with `store (pure M.header)`. This writes raw
  C source, not a framed `Text` value. `C.linkShared` publishes the shared
  object separately, using the same PIC objects and link command.

Both providers and the client import [Library.nk](../examples/modules/Library.nk).
The client needs no provider implementation or physical output names:

```haskell
header <- load (I.get Lib.headers p);
library <- load (I.get Lib.runtime p);
```

The [shared fields](../BUILD.md#sharing-a-typed-interface-between-projects)
give the client a file path and a `C.SharedLibrary Lib.host C.C`. Loading
these views needs no file reads. The compile derivation selects only the
header; the link derivation selects the runtime and the client object.

The [private-store test](../tests/modules.py) changes `module_B()` from
returning `'B'` (66) to returning 123. The header bytes stay identical.
On Nix 2.36.1 the results were:

| After the edit | Split | Independent |
| --- | --- | --- |
| Library objects A / B / C | reuse / change / reuse | reuse / change / reuse |
| Header identity | changes with the library | unchanged |
| Client object | recompile | reuse |
| Client executable | relink | relink |
| Program output | 198 → 255 | 198 → 255 |

The executable's runtime closure includes the shared object but not the
header in both cases. **Select an output to control what the consumer uses.**
Choose a separate producer when a result can be computed independently and
should survive changes to its siblings.

What did Naktam add to the underlying Nix derivations? Both providers use
the same checked link command. Passing an ordinary object instead of a PIC
object, or mixing targets or languages, fails before registration. `inspect`
shows the client's actual output selections without a store. The tradeoff
is that writing `dev` still requires an explicit builder convention. The
manifest carries identities, not a proof that a file matches the declared
ABI. The types don't change Nix's reuse rules. See the [commands](../BUILD.md#library-and-client-interchange)
to try both layouts.
