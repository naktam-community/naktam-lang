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

## Choose the boundary

All four entry points use the same `render`, `index` and `assemble`. A page
receives **one** source and its stable title, not a position or a directory.
A directory would have a single identity: editing B could change the input
of A even if the computation only used the `a.txt` suffix.

| Entry point | Known before reads | Deferred user results | Requested results for ABC |
| --- | --- | --- | ---: |
| [Whole](../examples/documents/whole.nk) | Collection | None | 1 |
| [Separate](../examples/documents/separate.nk) | Pages and collection | None | 4 |
| [Discovered](../examples/documents/discovered.nk) | Read description | Selected pages and collection | 4 |
| [Indexed](../examples/documents/indexed.nk) | Persist index, read its bytes | Selected pages and collection | 5 |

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
Both variants call `separate` after discovery. The graph cannot promise any
exports before the read succeeds.

## Register and realize

With a compatible [dynamic store](../BUILD.md#dynamic-exports-and-selectors),
try the indexed variant. These are explicit client operations, not steps in
the Naktam program:

```sh
cd examples/documents
set -- "a=store:$(nix store add a.txt)" "b=store:$(nix store add b.txt)" \
       "c=store:$(nix store add c.txt)" "collection=store:$(nix store add collection.txt)"
naktam inspect indexed.nk "$@"
naktam add indexed.nk "$@"
naktam build indexed.nk "$@"
```

`add` registers a manifest target for a deferred project. Realizing that
target returns the actual named identities. `build` above requests the
collection directly, without a client loop over the index. For static
projects omit `collection`; `add` returns the identities directly.

## What was reused?

[tests/documents.py](../tests/documents.py) compares each variant with its
own ABC baseline, reusing one private store. It checks full `.drv` paths,
`^out` selections, realized paths, decoded values and Nix build events. It
also forwards manifests through `main = pure`. Run `make test-dynamic` for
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
static pages the store can skip the render jobs themselves. The dynamic
variants share page and collection identities with **each other**, but their
realization strategy is different:

- The generator reads the chosen sources and computes payloads. A separate
  fixed writer takes the encoded bytes. Previously the writer also contained
  the entire generator program: changing just `Contents` rebuilt all three
  page writers. Now unchanged writers are reused. A changed generator may
  still redo pure rendering, including when it resumes after a read. A writer
  cache hit does **not** prove that rendering was skipped.
- On Nix 2.36.1 a cold ABC manifest request added eight staging builds per
  dynamic variant: an initial generator and three resumptions, plus three
  forwarding selectors and one manifest writer. Static variants needed none.
  The shared writer executable is a registered input, not a requested result.
  Dynamic selection and manifest requests are distinct; these counts are
  observations, not a language guarantee.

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
