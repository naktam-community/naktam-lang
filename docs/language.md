# Naktam language reference

[Grammar](#minimal-grammar) · [Types](#types-and-evidence) · [Standard library](#standard-library) · [Modules](#modules-and-packages) · [Editor](#diagnostics-and-editor)

## Minimal grammar

The parser has no keywords, including contextual declaration words. `module`, `import`, `as`, `export` and `rec` are ordinary identifiers. Files define modules, records describe their public interfaces, and the checker detects recursion. Prelude names and special operations still have their own binding rules.

Use a matching lambda as a conditional. Both arms must type-check, but only the selected body runs. This matters when a branch creates a derivation. `Bool.choose` in `Std.Bool` is an ordinary function. In strict evaluation both arguments run. Selected `build` and `native` can skip an unused argument; use pattern matching rather than relying on that optimization.

```haskell
main = {
  x = 1;
  y = x;
  \{ True => y; False => 0; } (x == 1)
}
```

The block binds `x` and then `y` with inferred types, and returns its last expression. The condition uses `==` (a `Bool`), not `===` (a proposition).

### Monadic bindings

`=` names a value. `<-` names the result of a computation and puts the
rest of the block in its continuation. For example, these two definitions
are equivalent:

```haskell
linear = {
  job = Some 20;
  x : Nat <- job;
  y = x + 1;
  _ <- Some y;
  pure (y * 2)
}

explicit = bind (Some 20) (x => bind (Some (x + 1)) (ignored => pure ((x + 1) * 2)))
```

An initializer and its annotation can see earlier bindings, never their own
name or a later binding. `x : Nat <- job` checks the **result**, not the
wrapper. `_ <- job;` sequences the computation without introducing a name.
A bare intermediate expression is not a statement. The last expression may
end with a semicolon and is returned directly: use `pure x` to lift a value.
Commas still separate record fields; `<-` isn't a field or declaration.

Each chain uses one computation constructor. `Some` establishes `Option`,
`readText` establishes `Build`, and a nested block in an ordinary initializer
can have its own constructor. Interpret failures explicitly when moving
between them. The arrows do not create a workspace, producer or persistence
boundary. See [module discovery](../examples/modules/Modules.nk),
[workspace commands](../examples/workspace.nk) and the
[Option laws](../examples/monads/Option.nk).

### Local annotations and inference

Use `name : Type = value;` to check a local binding against a type. An annotation can refer to earlier bindings, just like the value. You can mix typed and inferred bindings:

```haskell
!{ L = "Std/List.nk" }

identity = x => x

main = {
  xs : List Nat = [];
  n = identity 3;
  proof : n === 3 = Refl;
  names = L.map (r => r.name) [{ name = identity "Naktam" }];
  { numbers = listCons n xs, names = names }
}
```

The checker can use later arguments to check a callback: here the list tells it that `r` has a `name` field. It can also use the expected result type, for example in `xs : List Nat = L.map (x => x) [];`. Only checking order changes, not evaluation order.

For a top-level function like `identity = x => x`, the checker turns an unconstrained parameter type into an implicit type parameter. The inferred signature is `{a : Type} -> (x : a) -> a`. This does not apply to `main` or recursive definitions. A local binding instead shares one inferred type across all uses: `{ xs = []; listCons 1 xs }` works, but `{ xs = []; xs }` needs more information. For a polymorphic local, write `id : {a : Type} -> a -> a = x => x;`. See the [inference tests](../crates/cli/tests/inference.rs).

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

- `(n : Nat)` names an explicit parameter. `{a : Type}` lets the checker infer an argument by unification.
- `?{A}` or `?{x : A}` is an automatic parameter. Omitting it asks the checker for `evidence` of type `A`. For `n > 0` that means a proof; for `Equal Nat` or `Monad m` it means a [dictionary](#scoped-computational-dictionaries). Other requirements, such as `?{Nat}`, are rejected. A bare `?` is still an editor hole.
- In a call, `?{value}` supplies the next automatic argument at that position. Arguments follow the signature in order. The checker never skips a parameter to find a type that fits. For example, `positiveHalf 4` and `positiveHalf 4 ?{evidence}` ask for the same proof.
- `==` computes a `Bool`; `===` forms an equality proposition. The [comparison library](../crates/verify/src/comparators.nk) defines comparison of naturals, text, booleans, options and lists. `!=` uses [checked negation](../crates/verify/src/compare.nk). Two plain texts compare equal when each is a prefix of the other. Lists of different lengths compare unequal without comparing elements.
- `Refl` checks definitional equality. The elaborator can also replace it with a checked arithmetic proof, for example for `n + (n - n) === n`. `evidence` also considers local hypotheses, natural-number comparisons and positivity, concrete list membership, package requirements and record schemas. Solving is bounded and conservative. Unsupported or unresolved obligations are errors, not axioms.
- `Sigma Nat (n => n > 0)` describes a dependent pair. `certify 7` constructs one when that type is expected. `Pair`, `fst` and `snd` support general dependent pairs. The [pair declaration and projections](../crates/verify/src/pairs.nk) and [certification function](../crates/verify/src/certify.nk) are checked Naktam code. See [tests/pairs.nk](../tests/pairs.nk) for examples with data and proofs in either field.
- Blocks use semicolons, bind in order and end in an expression. Comma-separated records are nonrecursive. `Record s`, `HasField`, `Missing` and `extend` describe generic schemas; concrete schemas are inferred. [`HasField` and `Missing`](../crates/verify/src/schema.nk) compare the selected schema with a singleton or an empty row. See [tests/schemas.nk](../tests/schemas.nk).

The [order library](../crates/verify/src/order.nk) supplies checked Naktam proofs. For example, proving `5 > 2` uses `NatSucc ((5 - 2) - 1) === 5 - 2`. To prove `x * y > 0`, the checker applies the product theorem to proofs of `x > 0` and `y > 0`. It can also derive `x <= y` from `x < y` or `x === y`, but not the converse. See [tests/order.nk](../tests/order.nk).

`All p [x, y]` requires evidence for both `p x` and `p y`. Conversely, given a local proof of `All p [x, y]`, `evidence` can recover either fact. This is how `Requires ["cc", "ld"] keys` lets a function project `inputs.cc` without knowing the entire list of keys. It does not imply membership in a different list.

`evidence` can use local equalities in either direction and chain them when their endpoints have the same type. For example, `xy` and `zy` meet at `y`:

```haskell
join : {a : Type} -> (x : a) -> (y : a) -> (z : a) -> (x === y) -> (z === y) -> x === z
join = x => y => z => xy => zy => evidence
```

Replacing `evidence` with `Refl` here fails: the hypotheses do not make `x` and `z` definitionally equal. Search uses up to 64 same-type local equalities and does not rewrite unrelated terms. It chooses a direction for each step. Search compiles the [Naktam proofs of `sym` and `trans`](../crates/verify/src/lemmas.nk) into substitutions. Replay checks those steps without consulting the search templates. See [tests/equality.nk](../tests/equality.nk).

### Scoped computational dictionaries

A dictionary is a checked implementation of a named record interface.
Unlike a proof, it supplies code that runs. For example, `?{eq : Equal a}`
puts the selected implementation in scope as `eq` so `same` can call its
`equal` method.

```haskell
Equal : Type -> Type
Equal = a => { equal : a -> a -> Bool }

natEqual : Equal Nat
natEqual = { equal = x => y => x == y }

same : {a : Type} -> ?{eq : Equal a} -> a -> a -> Bool
same = x => y => eq.equal x y

main = [same 2 2, same ?{natEqual} 2 3]
```

`same 2 2` and `same ?{evidence} 2 2` both infer `a = Nat` before looking
for `Equal Nat`. The same search works in `eq : Equal Nat = evidence;`.
`same ?{natEqual} 2 3` supplies the implementation directly instead.

If a signature asks for `?{n > 0} -> ?{Equal Nat}` after `n`, then
`f 2 ?{natEqual}` is a type error: the first argument must prove `2 > 0`.
Use `f 2 ?{evidence} ?{natEqual}` to supply only the implementation, or
`f 2` to request both automatically.

During search, the nearest matching annotated local or dictionary
parameter wins over signed definitions in
this module, then signed exports of direct imports, then the prelude.
Only definitions already in scope participate. A private or transitive
import does not supply defaults. Two applicable implementations at the same
level are ambiguous, regardless of source or import order. The declared
interface name matters even when two records have the same fields.

An anonymous requirement `?{Equal a}` makes the dictionary available to
calls in the body without naming it. A definition with type
`{a : Type} -> ?{Equal a} -> Equal (List a)` supplies list equality by
recursively requesting element equality. Search is bounded and rejects
cycles and unsolved requirements. See [nested lists and a local alternative](../examples/monads/Equal.nk).
Dictionary resolution does not change the meaning of `==`.

#### Computation constructors and families

```haskell
!{ M = "Std/Monad.nk" }

collect : {m : Type -> Type} -> ?{Monad m} -> {a : Type}
       -> List (m a) -> m (List a)
collect = xs => M.traverse (x => x) xs

main = collect [Some 1, Some 2]
```

`m a` can be matched against a known application like `Option Nat`,
`Build Text` or `State Nat Text` (here `m = State Nat`). Inference does not
invent arbitrary type-level functions. Give an expected type, use
`pure ?{optionMonad} 1`, or use a concrete interface like `B.pure`.
The prelude retains the old Build interpretation of otherwise unconstrained
bare `pure` and `bind` calls for compatibility. Generic operations such as
`M.pure` never choose a constructor by searching for a dictionary.

[Monad](../crates/verify/src/monad.nk) is a checked record family. In a type
position `Monad m` denotes `(a : Type) -> (b : Type) -> Monad m a b`.
An implementation takes `a` and `b` and returns a small record of specialized
methods. In a generic function with `?{d : Monad m}`, `d.bind` infers these
type arguments; `(d a b).bind` spells out the specialization. The prelude
supplies `buildMonad` and `optionMonad`. [State](../examples/monads/State.nk)
implements the same interface entirely in Naktam. `Std.Option.bind` keeps
its continuation-first argument order; generic `bind` takes the action first.

### Using equality proofs

Given `xy : x === y`, choose the family that should change. `rewrite` moves a proof between propositions; `transport` moves a value between types. Both go from the left endpoint to the right.

```haskell
positive : {m : Nat} -> {n : Nat} -> (m === n) -> (m > 0) -> n > 0
positive = eq => h => rewrite (k => k > 0) eq h

-- With Vec from tests/transport.nk:
reindex : {a : Type} -> {m : Nat} -> {n : Nat} -> (m === n) -> Vec a m -> Vec a n
reindex = eq => xs => transport (Vec a) eq xs
```

`sym xy` reverses the direction. `trans xy yz` joins two proofs. `cong f xy` proves `f x === f y` for a function with a fixed small result type. Use `congType` for a type-valued family. For example, `congType (Vec a) eq` proves `Vec a m === Vec a n`, so `cast (congType (Vec a) eq) xs` is another way to implement `reindex`. `cast` takes an equality between small types, not a runtime type tag.

[`rewrite`, `transport` and `cast`](../crates/verify/src/equality.nk) are checked Naktam functions over one private equality substitution rule. `cast` uses the identity family on `Type`. The four [equality lemmas](../crates/verify/src/lemmas.nk) also pass both verification stages before becoming available as opaque proofs. Computational reduction contracts substitution only at matching endpoints. The elaborator can use six checked arithmetic laws to build explicit proof terms; the kernel never uses them as conversion shortcuts. A local equality does not change conversion.

Replay checks all seven operands of the private substitution rule. [Executable export](../crates/core/src/term.rs) then replaces each such application with its payload. During bootstrap the verifier also checks which arguments the equality wrappers can skip, including the [inverse operations](../crates/verify/src/pull.nk) used for arithmetic rewrites. The evaluator uses that layout even for partial applications. For example, a derivation mentioned only in a transported index does not create a build node. See [tests/transport.nk](../tests/transport.nk) and the [regression suite](../crates/cli/tests/transport.rs).

### Inductives and recursion

Use `=` to name an existing type or compute a type. Use `::=` to introduce a new type and its constructors. Only the type name goes on the left. On the right, put any uniform parameters first, each followed by `=>`, then a block of constructor signatures. End each signature with `;`, including the last. An empty block such as `Void ::= {}` declares a type with no constructors.

Without a signature, each parameter defaults to `Type` and the result is `Type`. For example, `Tree` below has type `Type -> Type`. The checker makes `a` implicit on `Leaf` and `Node`, so `Leaf 4` constructs a `Tree Nat`.

```haskell
Tree ::= a => {
  Leaf : a -> Tree a;
  Node : Tree a -> Tree a -> Tree a;
}

sum : Tree Nat -> Nat
sum = \{ Leaf n => n; Node l r => sum l + sum r; }

xs = Node (Leaf 4) (Node (Leaf 2) (Leaf 9))
count = foldTree (x => 1) (l => r => l + r) xs
proof : sum xs === 15
proof = Refl
main = [sum xs, count]
```

Supply a signature for parameters of other types or for **indices**. The leading binders after `::=` correspond to the first arguments in the signature. These parameters must stay the same in constructor results and recursive fields. The remaining arguments are indices, which can vary. In [Std/Vec.nk](../Std/Vec.nk), `a` is fixed but the length changes:

```haskell
Vec : Type -> Nat -> Type
Vec ::= a => {
  Nil : Vec a 0;
  Cons : {n : Nat} -> a -> Vec a n -> Vec a (n + 1);
}
```

With `Vec ::= { ... }` instead, both arguments would be indices and each constructor would need to bind its own `a`. This changes which arguments the generated recursion and induction rules can vary over.

Each data declaration exposes three eliminators, with handlers in constructor order. The fold is a checked constant-motive adapter over the recursor. `foldTree` replaces recursive children with their folded results. `recTree` takes a type-valued motive and `inductTree` takes a proposition-valued motive; their handlers receive original fields followed by one recursive result per recursive field. The scrutinee comes last. For indexed families the motive also takes the indices. Inspect the inferred signatures with `naktam types FILE`.

`Nat` and `List` have the same rules. Their generated folds are called `iterNat` and `iterList` so the ordinary prelude functions `foldNat` and `foldList` can keep their existing argument conventions. `iterNat base step n` passes only the previous result to `step`; `foldNat` also passes the predecessor. `iterList` takes the empty case first, whereas `foldList` takes the step first. Use `recList` when the step needs the original tail as well as its result.

When a recursor handler ignores a recursive result, the evaluator can skip computing it. For example, `recNat (n => Nat) 0 (n => ih => n)` takes the predecessor of a positive literal in one step, even for a very large number. The verifier records unused arguments before execution. Ordinary function calls keep their usual evaluation behavior.

A matching lambda can also define a [recursive type family](../tests/families.nk). For example, `Family 2` here computes to `List (List Nat)`:

```haskell
Family : Nat -> Type
Family = \{ NatZero => Nat; NatSucc n => List (Family n); }
```

Deeper recursive calls work too. Here `Alternating 4` is `List (List Nat)` and `Alternating 5` is `List (List Bool)`:

```haskell
Alternating : Nat -> Type
Alternating = \{
  NatZero => Nat;
  NatSucc NatZero => Bool;
  NatSucc (NatSucc n) => List (Alternating n);
}
```

The compiler uses a private eliminator whose handlers return a small type, or a function `Nat -> Type` selecting a small type for each required descendant. It cannot unpack an arbitrary hidden `Type` from a small datatype. This does not add a fourth public eliminator or make `Type` an inhabitant of itself.

You can match literals directly without expanding a number into a chain of heap objects. See [tests/compact.nk](../tests/compact.nk) for structural recursion and nested patterns.

```haskell
previous : Nat -> Nat
previous = \{ NatZero => 0; NatSucc n => n; }

first : List Nat -> Nat
first = \{ ListNil => 0; ListCons x _ => x; }

main = previous (first [8, 9])
```

Naktam detects self-calls in a top-level definition. Recursive functions need a signature and use the same `=` as any other definition. A local binding named `sum` shadows the function and does not count as a self-call.

After any leading lambdas, match on the decreasing argument. Recursive calls must pass a child reached through one or more recursive fields at that position. For example, in `Node (Node x _) _` a recursive call on `x` is allowed, but rebuilding the node and calling `sum` on it is not. The elaborator checks the calls including implicit arguments. Wildcards are `_`; use lowercase field binders.

[Lowering](../crates/verify/src/lower.rs) compiles ordered patterns to eliminators where possible. A call on an immediate child uses the corresponding recursor hypothesis. For deeper calls the recursor can carry a record of results at the required paths. Each field can have a different type: for example, a function returning `D n` can use a grandchild's result at the grandchild's own index. See [nested calls with changing arguments](../tests/descent.nk) and [dependent results](../tests/dependent-descent.nk).

[Deep proofs](../tests/proof-descent.nk) can use the same history while staying in `Prop`: the induction hypothesis passes its proof record to a consumer, rather than returning data. [Multiple indices](../tests/offsets.nk) can be packaged together and transported one at a time.

[Vector](../Std/Vec.nk) `head` and `tail` use the same source patterns as before. Lowering supplies a proof that the length is a successor, rules out `Nil` with a [checked contradiction](../crates/verify/src/index.nk), and transports the tail to the requested length. These are ordinary checked terms, not new kernel rules. A match that cannot be lowered is rejected.

Coverage excludes only constructors with provably incompatible indices. The checker can recover an index from `n + 1` but will not infer `n = k` from `n - 1 = k - 1`: both `0` and `1` subtract to `0` here. During normalization, a nested match that cannot yet be decided stays unevaluated rather than falling through to a wildcard.

## Standard library

```haskell
!{ L = "Std/List.nk", Nat = "Std/Nat.nk", V = "Std/Vec.nk" }

xs : V.Vec Nat 3
xs = V.Cons 1 (V.Cons 2 (V.singleton 3))
ys = V.map Nat.succ xs
main = L.sum (L.filter Nat.even (V.toList ys))
-- 6
```

The import map binds `L` to the bundled `Std.List` module, so `L.map` is available and `List` remains the prelude type constructor. Only direct imports introduce aliases. Dependencies are linked once even if several modules import them. The [sources](../Std/) are embedded in the CLI and language server. They use the same elaborator and core rechecker as your own modules. `Std/` never falls back to a workspace file. Rebuild after editing the bundled sources.

| Module | Examples |
|---|---|
| [Std.Bool](../Std/Bool.nk) | `not`, `choose`, `and`, `or`, `xor`, `notNot` |
| [Std.Nat](../Std/Nat.nk) | `succ`, `pred`, `even`, `odd`, `min`, `max`, `pow`, `factorial`, `succPositive` |
| [Std.List](../Std/List.nk) | `map`, `filter`, `foldLeft`, `append`, `concat`, `reverse`, `sum`, `head` returning `Option` |
| [Std.Monad](../Std/Monad.nk) | `Monad`, `buildMonad`, `optionMonad`, `pure`, `bind`, `map`, `apply`, `then`, `sequence`, `traverse`, `forEach` |
| [Std.Option](../Std/Option.nk) | `getOr`, `isSome`, `map`, `bind`, `toList`, `mapIdentity` |
| [Std.Vec](../Std/Vec.nk) | `Vec`, `Nil`, `Cons`, `singleton`, length-preserving `map`, `head`, `tail`, `toList`, `reindex` |
| [Std.Equality](../Std/Equality.nk) | `refl`, `join`, `cong2`, `applyAt` |
| [Std.Record](../Std/Record.nk) | `name`, `version`, `withField`, `withVersion` with schema evidence |
| [Std.Platform](../Std/Platform.nk) | `Linux`, `X86_64`, `AArch64`, `system` |
| [Std.Bytes](../Std/Bytes.nk) | `Bytes`, `empty`, `fromOctets`, `toOctets`, `length`, `append`, `slice`, `encodeUtf8`, `decodeUtf8`, `read`, `persist` |
| [Std.Codec](../Std/Codec.nk) | `Codec`, `binary`, `text`, `natural`, `list`, `encode`, `decode` |
| [Std.Permission](../Std/Permission.nk) | `Effects`, `none`, `build`, `join` |
| [Std.Scope](../Std/Scope.nk) | `Environment`, `Workspace`, `Unit` (workspace implementation) |
| [Std.Operation](../Std/Operation.nk) | Inspectable software operations and their `build` interpretation |
| [Std.C](../Std/C.nk) | `gcc`, `ccAt`, `source`, `sourceFile`, `generated`, `compileLocal`, `compileStored`, `compileStoredPIC`, `linkShared`, `compiler`, `cxxCompiler`, `Language`, `Translation`, `Binary`, `Unit`, `compile`, `compilePIC`, `library`, `link`, `objects`, `schedule`, `commands` |
| [Std.Config](../Std/Config.nk) | `Feature`, `Requirement`, `Header`, `Function`, `SSE2`, `Neon`, `definitions`, `header`, `checks` |
| [Std.ELF](../Std/ELF.nk) | `Product`, `Executable`, `Library`, `Static`, `install`, `strip`, `shrink`, `wrapperRpath` |
| [Std.Library](../Std/Library.nk) | `Objects`, `Inputs`, `archiver`, `Archive`, `Dynamic`, `Dependent`, `Dual`, `Separate`, `useArchive`, `useShared`, `layout`, `schedule`, `commands` |
| [Std.Object](../Std/Object.nk) | `Store`, `output` (use qualified names to distinguish the object type from the `Path.Store` root) |
| [Std.Path](../Std/Path.nk) | `Path root kind`, `store`, `storeFile`, `storeExecutable`, `work`, `output`, `tool`, `outputFile`, `dir`, `file`, `executable`, `bin` |
| [Std.Archive](../Std/Archive.nk) | `Tar`, `Gzip`, `Xz`, `Bzip2`, `Lzip`, `suffix`, `needs`, `KeepRoot`, `SingleRoot`, `extract` |
| [Std.Machine](../Std/Machine.nk) | `Word`, `Statement`, `Function`, `Program`, `function`, `call`, `sys`, `when`, `branch`, `loop`, `compile`, `publish` |
| [Std.Memory](../Std/Memory.nk) | `alloc`, `mark`, `reset`, `strlen`, `check`, `functions` |
| [Std.Buffer](../Std/Buffer.nk) | `buffer`, `data`, `size`, `text`, `slice`, `replace`, `routines` |
| [Std.LinuxFile](../Std/LinuxFile.nk) | `Descriptor`, `stdout`, `readInto`, `writeFrom`, `path`, `read`, `write`, `link`, `routines` |
| [Std.Directory](../Std/Directory.nk) | `install`, `routines` |
| [Std.LinuxProcess](../Std/LinuxProcess.nk) | `getenv`, `execute`, `parallel`, `routines` |
| [Std.Toolchain](../Std/Toolchain.nk) | `Tool`, `Kit`, `kit`, `manifest`, `resolve`, `compiler`, `cxxCompiler`, `archiver`, `Hardening`, `hardened`, `nixHardening` |
| [Std.Task](../Std/Task.nk) | `Plan`, `serial`, `parallelBy`, `map`, `interpret`, `flatten` |
| [Std.Process](../Std/Process.nk) | `Command root`, `command`, `append`, `argv`, `Set`, `execute`, `capture` |
| [Std.File](../Std/File.nk) | `readText`, `readBytes`, `readLocal`, `writeText`, `writeBytes`, `mkdir`, `copy`, `install`, `Edit`, `MakeDir`, `Write`, `Replace`, `Rewrite`, `Template`, `InPlace`, `Change` for unpacked source trees |
| [Std.Build](../Std/Build.nk) | `pure`, `bind`, `map`, `then`, `sequence`, `traverse`, `forEach`, `both`, `environment`, `withBindings`, `construct`, `constructOutputs`, `workspace`, `workspaceBytes`, `publish`, `select`, `provided`, `exportRef`, `Recipe`, `recipe`, `rename`, `appendArgs`, `withEnv`, `process`, `destination`, `bash`, `runCommand`, `fetchurl` |

`V.head` and `V.tail` require a vector of length `n + 1`, so `V.head V.Nil` fails at check time. `V.reindex` takes an equality proof, not a new length. See [tests/stdlib.nk](../tests/stdlib.nk) for a complete program and [the library tests](../crates/cli/tests/stdlib.rs) for rejected examples.

### Typed paths and processes

`Path root kind` tracks the location (`Store`, `Work`, `Output`, `Search`) and the intended use (`Directory`, `File`, `Executable`). `bin` turns a directory into an executable path under `bin/` without changing the root. A command keeps the root of its executable. `P.tool "cc"` is a `Search` executable resolved on the build environment’s `PATH`, not an absolute Nix builder. `Build.process` requires a store executable, while `TestVersion` in the catalog requires an installed output executable.

For instance, [tests/copy.nk](../tests/copy.nk) uses `cp` itself as the Nix builder. No Bash input is needed:

```haskell
!{ B = "Std/Build.nk", P = "Std/Path.nk", C = "Std/Process.nk" }
main = inputs => {
  tools = P.store inputs.coreutils;
  source = P.bin tools "true";
  cmd = C.command (P.bin tools "cp") ["--", P.render source, B.destination P.outputFile];
  { default = package (B.process "x86_64-linux" "copy-true" cmd) }
}
```

`B.destination` resolves an `Output` path using Nix's placeholder for `out`. Nix substitutes it in the argument vector before the builder starts. A literal `"$out"` would instead be passed unchanged. For stdout, use `Cmd.capture w cmd bindings` in a workspace. [The wrapper example](../examples/Build.nk) explicitly requests Bash instead because `emit` handles only ordinary recipes.

`File.Replace (P.file P.work "Makefile") "old" "new"` describes an edit, not an immediate effect. The package interpreter applies edits in order after unpacking and patching. Store and output paths are not valid edit targets. The indices track declared intent, not file existence, permissions or symlink resolution. Path components are trusted text; the phase adapter rejects `..` components in edit and version-check paths, but the types are not a filesystem sandbox.

## Modules and packages

Each file is a module. A leading `!{ ... }` map names dependencies and a final record defines the public interface. Both are optional. For example, `Totals.nk` can expose a function under a different name, re-export a polymorphic function, and publish a computed value:

```haskell
!{ L = "Std/List.nk" }

offset = 2
adjust = xs => L.sum xs + offset

{ total = adjust, map = L.map, answer = 40 + offset }
```

Its sibling `Main.nk` can use all three fields, but cannot access `offset` or `adjust` directly:

```haskell
!{ T = "Totals.nk" }
main = T.total (T.map (n => n + 1) [1, 2]) + T.answer
```

- Paths are literal sibling filenames such as `"Totals.nk"` or bundled paths such as `"Std/List.nk"`. The stem must be an identifier. Imports are transitive and must be acyclic. The prelude is implicit.
- `!{ _ = "Totals.nk" }` brings the public names into scope without a prefix. Multiple `_` imports must have disjoint names and cannot conflict with local top-level declarations.
- Start the final record at column one on its own line. Indent a record argument when continuing an application on a new line. Export fields do not bind names for one another. A file without an export record is private by default.
- Direct references preserve declaration identity, including types, constructors, generated eliminators and proofs. List each public name explicitly, as in [Std/Vec.nk](../Std/Vec.nk). Inline expressions are checked like ordinary definitions. The executable entry point is still a top-level `main`.

**Migrating older programs:** delete module headers, explicit prelude imports and `rec` prefixes. Replace `import Build as Recipe` with `!{ Recipe = "Build.nk" }`. Move `export` annotations to a final record, for example `{ greeting = greeting }`. The old declaration syntax is no longer accepted.

[examples/Build.nk](../examples/Build.nk) exports a reusable recipe. Its client [examples/modular.nk](../examples/modular.nk) uses the inferred record schema:

```haskell
!{ Recipe = "Build.nk" }

main = pkgs => {
  recipe = Recipe.greeting pkgs.bash pkgs.hello;
  result = package (override recipe { name = "modular-greeting" });
  { modular = result }
}
```

`main` may be a value or a function of construction inputs. The checker verifies a function entry against the **actual input names and kinds**, even for unused requirements. For `Packages keys`, `pkgs.name` requires membership evidence; `pkgs[key]` returns `Option Drv`. `override pkgs { hello = pkgs.other }` replaces an existing input with another derivation. On a record, `override` preserves existing fields and types. A literal replacement uses those field types to check lambdas, empty lists and indexed constructors. The [checked record policy](../crates/verify/src/row-policy.nk) defines `merge` and `override` in terms of `overlay`, which transfers every binding of the right record and checks that its key list is complete. `merge` requires disjoint records. `insert` copies a single field under the requested label, requiring evidence that the label is absent.

`drv` and `package` accept a literal or computed record with `name`, `system`, `builder` and `args`, plus optional `env` (a record of text values, excluding reserved Nix attributes). Interpolating `${dep.out}` preserves the dependency in the builder, arguments or environment. Construction commands accept `Objects` or a record of `Drv` or `Store` exports, optionally wrapped in `Build`. See the [construction interface](../BUILD.md). For input-addressed builds, `outputs : List Text` declares one or more distinct output names (default `["out"]`). Each gets its own environment variable, which must not be shadowed in `env`.

For a fixed-output file, add `sha256 : Text` to the specification (not `env`). `graph`, `emit`, `add` and `build` require a context-free, canonical SHA-256 SRI string. Nix checks the actual file contents. `Build.fetchurl name url sha256` uses `builtin:fetchurl` without any locked inputs; it hashes the downloaded bytes, not an unpacked directory. For example, a standalone `main.nk` with no lock:

```haskell
!{ Build = "Std/Build.nk" }
main = { default = Build.fetchurl "hello-2.12.3.tar.gz"
  "https://ftp.gnu.org/gnu/hello/hello-2.12.3.tar.gz"
  "sha256-DV9gFUOC/uELEUocNOeF2LH0kgc64tOm97FHaHs2aqA=" }
```

For a simple build, `Build.runCommand` checks that `bash` is among the inputs. For a customizable recipe, use `Build.bash`, then `Build.rename` or `Build.appendArgs`, optionally add `Build.withEnv`, and pass the result to `package`.

```haskell
!{ Build = "Std/Build.nk" }
main = pkgs => { default = Build.runCommand pkgs "x86_64-linux" "hello" "echo hello > $out" }
```

### Publishing a wrapper

Run the compiler on the entry file. It follows sibling imports and loads the bundled standard library itself. From the repository root:

```sh
naktam emit examples/main.nk > examples/main.nix
naktam emit examples/modular.nk > examples/modular.nix
nix build ./examples#modular
```

For example, [examples/flake.nix](../examples/flake.nix) imports the generated functions like this:

```nix
let inputs = { inherit (pkgs) bash hello; };
in import ./main.nix inputs // import ./modular.nix inputs
```

Use the exact input names from the lock or passed to `emit`: package membership tests have already run. Paths are supplied later, so the wrapper does not hard-code the author's store paths. It preserves dependency references in builders, arguments and environment values. No compiler runs inside Nix evaluation, and no import-from-derivation is needed.

Commit the generated files alongside the flake. **Regenerate them after changing a source file, an imported module or the input names.** `nix build` uses the last generated version; `naktam build` always reads the sources. `make test` checks the example wrappers for drift.

## Diagnostics and editor

Hover over `<-` to inspect the inferred `Monad` requirement, selected
implementation and `bind` type. Hover over a call to see its inferred
dictionaries and prerequisites. Go-to-definition on `<-` follows the selected
dictionary when it has a source location. The result binder and its
initializer have different types, e.g. `Text` and `Build Text`.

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

Replace `?` with `Refl`. Holes always block verification. The CLI reports the originating file and range, including imported files.

Run `naktam-lsp` over stdio with full-document sync. The server reads input names, types and selections from the sibling `naktam.lock` of each local document. Set `initializationOptions.inputs` to an array of package names to override lock discovery. It provides versioned UTF-16 diagnostics, expression types and hole goals on hover, completion, definition and references, full semantic tokens and quick fixes for holes. Suggestions include matching locals, `Refl` and `evidence` when applicable. Open buffers take precedence over disk. Editing a dependency invalidates importing roots through Salsa; the editor can also send `workspace/didChangeWatchedFiles` for external edits. The server never registers derivations.

Complete bundled filenames after `"Std/` in the import map and exported members after an alias such as `L.`. Definitions in the standard library use virtual URIs such as `naktam-std:///Std/List.nk`. Clients can fetch the read-only source string with the `naktam/stdlibSource` request and parameters `{"textDocument":{"uri":"naktam-std:///Std/List.nk"}}`.
