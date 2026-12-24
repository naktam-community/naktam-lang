# M9: nested modules and explicit local source libraries

At `22874fb`, both `"Local/Basic.nk"` and `"Mathlib/GroupTheory.nk"`
failed at the import string: the parser required a sibling or `Std/`
module. Relaxing only that check made the linker look for `Local.Basic.nk`.
Even joining paths correctly would not suffice: naming a sibling `Basic`
when reached indirectly and `Local.Basic` when reached directly would make
names depend on traversal order.

## Example

Run from the research checkout with `naktam-mathlib` beside it:

```sh
nix develop .#formal -c cargo build --locked --workspace
cli=target/debug/naktam
lib=Mathlib=../naktam-mathlib
"$cli" check tests/m9/Client.nk --library "$lib"
"$cli" check --reduced tests/m9/Client.nk --library "$lib"
"$cli" eval tests/m9/Client.nk --library "$lib"  # True
"$cli" check --reduced tests/m9/All.nk --library "$lib"
```

[Client.nk](../tests/m9/Client.nk) imports the external `GroupTheory`
directly, through its sibling `GroupHom`, and through a local nested
[theorem](../tests/m9/Algebra/Double.nk). All three routes use the same
`Mathlib.GroupTheory` declarations. The client checks the identity
homomorphism and double inversion, then evaluates the inverse of `False`
in the XOR group followed by `Std.Bool.not`.

[All.nk](../tests/m9/All.nk) combines `Examples` and `FieldTheory` to
include the 13-module corpus in one program. It consumes a proof exported
by `Examples` at a type expressed using a direct `GroupTheory` import.
These fixtures are optional: the regular suite creates temporary local
libraries and needs no external checkout.

## Resolution and boundaries

- [Syntax](../crates/syntax/src/lib.rs) accepts slash-separated identifier
  components in the existing quoted `.nk` form. Traversal, interpolation,
  absolute paths, dotted stems and empty segments are rejected.
- The CLI and editor supply [explicit source directories](usage.md#use-a-local-source-library)
  to the same [workspace](../crates/db/src/project.rs). `Std/` remains
  embedded. Configured prefixes are exact, not a search path. Everything
  else is relative to **the importing file**, including bare siblings
  within an external library. No auto-discovery, download or package lock.
- The [resolver](../crates/db/src/libraries.rs) uses the library name and
  root-relative path for external namespaces and the entry-relative path
  for local ones. The file key deduplicates diamonds and catches cycles.
  Explicit directory roots are canonicalized and may not overlap. Within
  a tree identity is by module path, not inode: don't use symlinks to give
  one module multiple names. Source checkouts are trusted as filesystems;
  path validation does not provide a symlink sandbox.
- Discovery uses a breadth-first queue with the linker's 128-module depth
  limit. Open documents override disk; stale closed dependencies disappear
  on refresh. Tracked linking reads only Salsa inputs. Export checks and
  direct-import dictionary visibility are unchanged. The checker replays
  the entire linked program; there is no trusted library cache.

## Tests and observations

[CLI tests](../crates/cli/tests/imports.rs) exercise imported data identity,
local and external routes to the same file, lookalikes, a private false
proof, missing dependencies, cycles and unusable library configurations.
[Database tests](../crates/db/src/project.rs) distinguish identical stems
in different directories. [Dictionary tests](../crates/cli/tests/dictionaries.rs)
check that a nested module's direct instance is not visible transitively.
The [editor test](../crates/lsp/src/main.rs) uses a directory with spaces,
unsaved edits, dependency deletion, completion on an unfinished projection
and diagnostics at the importing string. In a separate stdio run, the real
client had no diagnostics and definition lookup reached `boolXorGroup` at
line 169 of the external `GroupTheory.nk`.

Five rotating runs per configuration on Linux x86-64, fresh debug
`check --reduced` processes including imports. The flat control placed the
two client files alongside temporary copies of the unchanged library,
removing only the clients' directory prefixes.

| Compiler and client | Median ms | Peak KiB |
|---|---:|---:|
| M8, flat | 2,123.1 | 40,824 |
| M9, flat | 2,202.5 | 40,916 |
| M9, nested and external | 2,232.6 | 41,064 |

The two client files have no explicit hidden applications, positional
projections or proof wrappers. The combined external check passed in
54.944 s. Separately, `python3 tests/mathlib.py --library ../naktam-mathlib`
passed the probes and all 13 unchanged modules in 100.164 s of module
checks, peak child RSS 291,704 KiB. The run overlapped other tests. For
noisy timings, three alternating checks per compiler gave median seconds
(M8 → M9) of 0.287 → 0.274 for Logic, 0.392 → 0.388 for NatTheory,
1.652 → 1.643 for GroupTheory, 0.432 → 0.437 for SetTheory and
0.455 → 0.451 for Apartness. No repeatable slowdown above 10% appeared.

`nix develop .#formal -c env RUST_TEST_THREADS=4 make verify` passed,
including integration and object checks, kernel-boundary tests, the Lean
audit and 8,107 matching Rust/Lean cases. The kernel, evaluator and external
Mathlib checkout were not modified.
