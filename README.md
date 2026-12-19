# Naktam

Naktam is an experimental dependently typed build language. The parser, type checker, evidence solver, evaluator, CLI and language server run in Rust. The native Nix evaluator plugin has a small C++ shim. **No external proof assistant, generated verifier source or subprocess is used for checking.**

The CLI and the plugin share one verification gate. Evaluation consumes the checked core terms, including inferred arguments, rather than reinterpreting the source syntax. `check`, `types`, `eval` and `graph` do not call Nix. The `add` command and the native plugin register derivations; neither builds them during evaluation.

## Quick start

With flake-enabled Nix on `x86_64-linux`:

```sh
nix develop
make test
export PATH="$PWD/target/debug:$PATH"
naktam eval tests/indexed.nk              # 2
naktam eval tests/tree.nk                 # [15, 3, 3, 4]
naktam eval tests/equality.nk             # True
naktam types tests/tree.nk                # includes foldTree, recTree and inductTree
naktam check examples/main.nk bash hello
naktam graph examples/modular.nk bash hello
```

For a release package run `nix build .` from the repository root and use `result/bin`. For just the Rust compiler and editor, a compatible Rust toolchain and `cargo build --locked --workspace` suffice. `cargo test --locked --workspace` includes the language, diagnostics, incremental project and stdio editor tests. `make test` additionally compiles the C++ plugin, checks a native error, builds three example outputs in pure mode with import-from-derivation disabled, checks their contents and compares their `.drv` paths to the standalone backend.

The flake pins Nix **2.35.6**, including the evaluator headers. Load only `naktam.so` into the matching evaluator. After `make plugin` in the development shell:

```sh
(
  export NIX_CONFIG="plugin-files = $PWD/target/debug/naktam.so
pure-eval = true
allow-import-from-derivation = false"
  cd examples
  nix build
  cat result                   # Hello, world!
  nix build .#greeting
  nix build .#modular
)
```

The release plugin is `result/lib/naktam.so`; keep its package rooted. See [examples/flake.nix](examples/flake.nix). The standalone command `naktam add examples/main.nk bash="$bash_drv" hello="$hello_drv"` takes existing absolute `.drv` paths with static `out` outputs. [tests/integration.sh](tests/integration.sh) shows how to obtain those paths from the locked inputs.

## Types and evidence

```haskell
fromOption : {a : Type} -> a -> Option a -> a
fromOption = fallback => \{ None => fallback; Some x => x; }

positiveHalf : (n : Nat) -> ?{positive : n > 0} -> Nat
positiveHalf = n => divide n 2

main = {
  x = fromOption 0 (Some 8);
  positiveHalf x
}
```

- `{a : Type}` introduces an inferred argument. `(n : Nat)` names an explicit parameter that may appear in the result type. `?{P}` or `?{p : P}` requests a proof. These binders are inserted at use sites; they are not editor holes.
- `==` computes a `Bool`; `===` forms an equality proposition. `Refl` checks definitional equality. `evidence` also considers local hypotheses, natural-number comparisons and positivity, concrete list membership, package requirements and record schemas. Solving is bounded and conservative. Unsupported or unresolved obligations are errors, not axioms.
- `Sigma Nat (n => n > 0)` describes a dependent pair. `certify 7` constructs one when that type is expected. `Pair`, `fst` and `snd` support general dependent pairs. See [tests/indexed.nk](tests/indexed.nk).
- Blocks use semicolons, bind in order and end in an expression. Comma-separated records are nonrecursive. `Record s`, `HasField`, `Missing` and `extend` describe generic schemas; concrete schemas are inferred. See [tests/schemas.nk](tests/schemas.nk).

`evidence` can use local equalities in either direction and chain them when their endpoints have the same type. For example, `xy` and `zy` meet at `y`:

```haskell
join : {a : Type} -> (x : a) -> (y : a) -> (z : a) -> (x === y) -> (z === y) -> x === z
join = x => y => z => xy => zy => evidence
```

Replacing `evidence` with `Refl` here fails: the hypotheses do not make `x` and `z` definitionally equal. Search uses up to 64 same-type local equalities and does not rewrite unrelated terms. See [tests/equality.nk](tests/equality.nk).

### Inductives and recursion

```haskell
Tree a ::= Leaf a | Node (Tree a) (Tree a)

sum : Tree Nat -> Nat
rec sum = \{ Leaf n => n; Node l r => sum l + sum r; }

xs = Node (Leaf 4) (Node (Leaf 2) (Leaf 9))
count = foldTree (x => 1) (l => r => l + r) xs
proof : sum xs === 15
proof = Refl
main = [sum xs, count]
```

Each data declaration generates three eliminators, with handlers in constructor order. `foldTree` replaces recursive children with their folded results. `recTree` takes a type-valued motive and `inductTree` takes a proposition-valued motive; their handlers receive original fields followed by one recursive result per recursive field. The scrutinee comes last. For indexed families the motive also takes the indices. Inspect the inferred signatures with `naktam types FILE`.

`rec` belongs on a definition with a signature. After any leading lambdas, match on the decreasing argument. Recursive calls must pass a child reached through one or more recursive fields at that position. For example, in `Node (Node x _) _` a recursive call on `x` is allowed. The checker tracks binder identities in the elaborated term, including implicit arguments; rebinding the same name does not count. Wildcards are `_`; use lowercase field binders. See [tests/tree.nk](tests/tree.nk) and [core tests](crates/cli/tests/core.rs).

Coverage excludes only constructors with provably incompatible indices. The checker can recover an index from `n + 1` but will not infer `n = k` from `n - 1 = k - 1`: both `0` and `1` subtract to `0` here. During normalization, a nested match that cannot yet be decided stays unevaluated rather than falling through to a wildcard.

## Modules and packages

`import Build as Recipe` reads the sibling `Build.nk`. `import Build` uses `Build` as the namespace. Module headers are optional; if present on an imported file they must match the import. Only names marked `export` are available to importers. Mark the signature or definition of a function, or the data declaration to export its constructors and generated eliminators. The prelude is implicit; `import Prelude` is also accepted. Imports are local, transitive and acyclic.

[examples/Build.nk](examples/Build.nk) exports a reusable recipe. Its client [examples/modular.nk](examples/modular.nk) uses the inferred record schema:

```haskell
module Modular
import Build as Recipe

main = pkgs => {
  recipe = Recipe.greeting pkgs.bash pkgs.hello;
  result = package (override recipe { name = "modular-greeting" });
  { modular = result }
}
```

`main` may be a value or a function of package inputs. The checker verifies a function entry against the **actual input names**, even for unused requirements. `pkgs.name` requires membership evidence; `pkgs[key]` returns `Option Drv`. `override pkgs { hello = pkgs.other }` replaces an existing input with another derivation. On a record, `override` preserves existing fields and types. `merge` instead requires disjoint records and `overlay` prefers the right record.

`drv` and `package` accept a literal or computed record with `name`, `system`, `builder` and `args`, plus optional `env` (a record of text values, excluding reserved Nix attributes). Interpolating `${dep.out}` preserves the dependency in the builder, arguments or environment. A build returns a record of derivations.

The plugin never discovers modules through ambient filesystem access. Supply every imported source explicitly, including transitive imports. Nix reads them under its evaluation policy:

```nix
builtins.naktam {
  src = ./modular.nk;
  modules.Build = ./Build.nk;
  inputs = { inherit (pkgs) bash hello; };
}
```

## Diagnostics and editor

Save this as `proof.nk`:

```haskell
refl : (n : Nat) -> n === n
refl = n => ?
```

`naktam check proof.nk` reports:

```text
Error: proof.nk:2:13: unresolved expression or proof hole ?
n : Nat
⊢ n = n
  refl = n => ?
              ^
```

Replace `?` with `Refl`. Holes always block verification. The CLI reports the originating file and range, including imported files. The plugin labels the entry `<naktam>`.

Run `naktam-lsp` over stdio with full-document sync. Set `initializationOptions.inputs` to an array of package names. It provides versioned UTF-16 diagnostics, expression types and hole goals on hover, completion, definition and references, full semantic tokens and quick fixes for holes. Suggestions include matching locals, `Refl` and `evidence` when applicable. Open buffers take precedence over disk. Editing a dependency invalidates importing roots through Salsa; the editor can also send `workspace/didChangeWatchedFiles` for external edits. The server never registers derivations.

## Trust boundary and limits

The trusted implementation is now the Rust checker and prelude, not an independently audited proof kernel. [Core terms](crates/core/src/term.rs) use unique binder IDs. [Verification](crates/verify/src/lib.rs) performs bidirectional checking, scoped unification, normalization and discharge of evidence before issuing `Verified`. The [evaluator](crates/eval/src/lib.rs) runs those elaborated terms. These implementations are tested together, not formally proved equivalent.

The [soundness regression suite](crates/cli/tests/soundness.rs) pairs invalid programs with accepted examples. Run it with `cargo test --locked -p naktam-cli --test soundness`. Equality retains the type of its operands even when proofs erase to the same runtime value. Inference does not guess a function or record from equal application results or projections alone.

- There is no general tactic engine, unbounded conversion or complete inference. Explicit signatures or motive annotations may be needed. Equality and evidence are deliberately distinct from runtime comparison.
- Inductives support direct, strictly positive recursive fields with uniform parameters. Mutual recursion, higher-order recursive fields, and general well-founded recursion are not supported. Index refinement is conservative. Naturals and lists retain `foldNat`, `foldList`, `inductNat` and `inductList`.
- Modules are sibling files, not a package registry. Incremental checks are cached per importing root, not per expression. References cover open projects and their imported files. Incomplete documents use best-effort completion.
- Interpolation does not support nested braces. The Nix backend targets single-output, input-addressed derivations on `/nix/store`.
