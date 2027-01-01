# Naktam language reference

[Grammar](#minimal-grammar) · [Types](#types-and-evidence) · [Standard library](#standard-library) · [Modules](#modules-and-packages) · [Editor](#diagnostics-and-editor)

For a step-by-step introduction, start with [your first program](tutorial.md).

## Minimal grammar

The parser has no keywords, including contextual declaration words. `module`, `import`, `as`, `export` and `rec` are ordinary identifiers. Files define modules, records describe their public interfaces, and the checker detects recursion. Prelude names and special operations still have their own binding rules.

Use a matching lambda as a conditional. Both arms must type-check, but only the selected body runs. This matters when a branch creates a derivation. Do not rely on ordinary function arguments being lazy: full graph evaluation can force arguments that selected `build` and `native` skip.

```haskell
main = {
  x = 1;
  y = x;
  \{ True => y; False => 0; } (x == 1)
}
```

The block binds `x` and then `y` with inferred types, and returns its last expression. The condition uses `==` (a `Bool`), not `===` (a proposition).

### When does an expression run?

`naktam eval` normally evaluates block bindings and ordinary function
arguments eagerly. `B.choose condition left right` from `Std/Bool.nk` is
an ordinary call: both alternatives can run. Use a matching lambda when
the unselected computation must not run.

For a selected construction output, the evaluator can defer bindings,
function arguments and record fields, then share their values on demand.
This lets it skip unrelated recipes. It is not a general promise of lazy
evaluation: for example, constructing a list evaluates its elements. Graph
construction is separate from realizing artifacts.

`naktam check` has a different reason to compute: it may need to compare
types or prove an equality. For `skip = (x : Nat) => 4`, checking
`skip expensive === 4` can avoid computing `expensive`, but it still has
to check that `expensive` has type `Nat`. See [demand during conversion](DEMAND.md).

### Infix operators

`a + b` means `_+_ a b`. Likewise `a N.+ b` means `N._+_ a b`.
The two underscores mark argument positions. The canonical name works in
definitions, partial applications, import patterns, records and exports.
Keep the qualifier, dot and symbol together, including `L..~` for `L._.~_`.

```haskell
!{ N = "Std/Nat.nk", { _&_, _>>>_ } = "Std/Function.nk" }

adjust = N.succ >>> _*_ 2
main = {
  total = foldList _+_ 0 [1, 2, 3];
  _+_ = _*_;
  [total + 2, total N.+ 2, total & adjust]
}
```

This returns `[12, 8, 14]`. The local `_+_` changes only unqualified
uses after its initializer. Qualification never changes precedence.
The vocabulary is fixed; there are no operator declarations or sections.

| Precedence | Grouping | Notation | Provided by |
|---:|---|---|---|
| 10 | left | function application | syntax |
| 9 | right | `<<<` `>>>` | `Std.Function` |
| 8 | left | `^.` | `Std.Lens` |
| 8 | right | `^` | prelude |
| 7 | left | `*` `/` | prelude |
| 6 | left | `+` `-` | prelude |
| 4 | none | `==` `!=` `<` `<=` `>` `>=` `===` | prelude |
| 4 | left | `<$>` | `Std.Functor` |
| 4 | left | `<*>` `<*` `*>` | `Std.Applicative` |
| 4 | right | `.~` `%~` `?~` | `Std.Lens` |
| 3 | right | `&&` | prelude |
| 2 | right | `\|\|` | prelude |
| 1 | left | `>>=` `>>` | `Std.Monad` |
| 1 | left | `<&>` | `Std.Functor` |
| 1 | left | `&` | `Std.Function` |
| 1 | right | `=<<` `>=>` `<=<` | `Std.Monad` |
| 0 | right | `$` | `Std.Function` |

Projection and adjacent indexing bind more tightly than application. Arrows
bind below `$`. Parenthesize comparisons and mixed associativities at the
same precedence: `(x == y) === True`, not `x == y === True`. `<-` is only
a block binding marker. The prelude Boolean functions short-circuit in
both spellings. `Std.Nat` re-exports natural arithmetic and comparisons;
`Std.Numeric` exports dictionary-based `+`, `*`, `^` and group subtraction
`-`, distinct from truncated natural subtraction. Both `x / n` and `_/_ x n`
require evidence of `n > 0`.

`_===_` always denotes logical equality and cannot be rebound. To pass
an equality as a value, give its operand type with a signature or use
`_===_ @{Nat}`. `Std.Lens` provides `Lens s a` with `get : s -> a` and
`set : a -> s -> s`. Use `x ^. field` to read, `field .~ value` to set,
`field %~ f` to modify, and `field ?~ value` to set `Just value`.
See [Operators.nk](../examples/Operators.nk) for a complete example.

### Monadic bindings

`=` names a value. `<-` names the result of a computation and puts the
rest of the block in its continuation. For example, these two definitions
are equivalent:

```haskell
linear = {
  job = Just 20;
  x : Nat <- job;
  y = x + 1;
  _ <- Just y;
  pure (y * 2)
}

explicit = bind (Just 20) (x => bind (Just (x + 1)) (ignored => pure ((x + 1) * 2)))
```

An initializer and its annotation can see earlier bindings, never their own
name or a later binding. `x : Nat <- job` checks the **result**, not the
wrapper. `_ <- job;` sequences the computation without introducing a name.
A bare intermediate expression is not a statement. The last expression may
end with a semicolon and is returned directly: use `pure x` to lift a value.
Commas still separate record fields; `<-` isn't a field or declaration.

Each chain uses one computation constructor. `Just` establishes `Maybe`,
`readText` establishes `Build`, and a nested block in an ordinary initializer
can have its own constructor. Interpret failures explicitly when moving
between them. The arrows do not create a workspace, producer or persistence
boundary. See [module discovery](../examples/modules/Modules.nk),
[workspace commands](../examples/workspace.nk) and the
[Maybe laws](../examples/monads/Maybe.nk).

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

For a top-level function like `identity = x => x`, the checker turns an unconstrained parameter type into an implicit type parameter. The inferred signature is `@{a : Type} -> (x : a) -> a`. This does not apply to `main` or recursive definitions. A local binding instead shares one inferred type across all uses: `{ xs = []; listCons 1 xs }` works, but `{ xs = []; xs }` needs more information. For a polymorphic local, write `id : @{a : Type} -> a -> a = x => x;`. See the [inference tests](../crates/cli/tests/inference.rs).

## Types and evidence

```haskell
fromMaybe : @{a : Type} -> a -> Maybe a -> a
fromMaybe = fallback => \{ Nothing => fallback; Just x => x; }

positiveHalf : (n : Nat) -> ?{positive : n > 0} -> Nat
positiveHalf = n => divide n 2

main = {
  x = fromMaybe 0 (Just 8);
  positiveHalf x
}
```

- `(n : Nat)` names an explicit parameter. `@{a : Type}` lets the checker infer an argument by unification.
- `?{A}` or `?{x : A}` is an automatic parameter. Omitting it asks the checker for `evidence` of type `A`. For `n > 0` that means a proof; for `Equal Nat` or `Monad m` it means a [dictionary](#scoped-computational-dictionaries). [User-defined inductives](#inductive-dictionaries-and-indexed-witnesses) can also supply computational arguments. Prelude data such as `?{Nat}` is not searchable. A bare `?` is still an editor hole.
- In a call, `?{value}` supplies the next automatic argument at that position. Arguments follow the signature in order. The checker never skips a parameter to find a type that fits. For example, `positiveHalf 4` and `positiveHalf 4 ?{evidence}` ask for the same proof.
- `==` computes a `Bool`; `===` forms an equality proposition. The [comparison library](../crates/verify/src/comparators.nk) defines comparison of naturals, text, booleans, `Maybe` values and lists. `!=` uses [checked negation](../crates/verify/src/compare.nk). Two plain texts compare equal when each is a prefix of the other. Lists of different lengths compare unequal without comparing elements.
- `Refl` checks definitional equality. The elaborator can also replace it with a checked arithmetic proof, for example for `n + (n - n) === n`. `evidence` also considers local hypotheses, natural-number comparisons and positivity, concrete list membership, package requirements and record label freshness. Solving is bounded and conservative. Unsupported or unresolved obligations are errors, not axioms.
- `Sigma Nat (n => n > 0)` describes a dependent pair. `certify 7` constructs one when that type is expected. `Pair`, `fst` and `snd` support general dependent pairs. The [pair declaration and projections](../crates/verify/src/pairs.nk) and [certification function](../crates/verify/src/certify.nk) are checked Naktam code. See [tests/pairs.nk](../tests/pairs.nk) for examples with data and proofs in either field.
  The expected type for `Pair` or `certify` can be a transparent alias:
  given `Both = a => Sigma a (x => a)`, `Pair True False` checks against
  `Both Bool`. The constructor still needs an expected type; it does not
  guess a dependent family from the two components.
- Blocks use semicolons, bind in order and end in an expression. Comma-separated records are nonrecursive. For [generic records](#records-as-indexed-products), import `Std/Record.nk` or `Std/RecordGadt.nk`; see [tests/schemas.nk](../tests/schemas.nk).

The [order library](../crates/verify/src/order.nk) supplies checked Naktam proofs. For example, proving `5 > 2` uses `NatSucc ((5 - 2) - 1) === 5 - 2`. To prove `x * y > 0`, the checker applies the product theorem to proofs of `x > 0` and `y > 0`. It can also derive `x <= y` from `x < y` or `x === y`, but not the converse. See [tests/order.nk](../tests/order.nk).

`All p [x, y]` requires evidence for both `p x` and `p y`. Conversely, given a local proof of `All p [x, y]`, `evidence` can recover either fact. This is how `Requires ["cc", "ld"] keys` lets a function project `inputs.cc` without knowing the entire list of keys. It does not imply membership in a different list.

`evidence` can use local equalities in either direction and chain them when their endpoints have the same type. For example, `xy` and `zy` meet at `y`:

```haskell
join : @{a : Type} -> (x : a) -> (y : a) -> (z : a) -> (x === y) -> (z === y) -> x === z
join = x => y => z => xy => zy => evidence
```

Replacing `evidence` with `Refl` here fails: the hypotheses do not make `x` and `z` definitionally equal. Search uses up to 64 same-type local equalities and does not rewrite unrelated terms. It chooses a direction for each step. Search compiles the [Naktam proofs of `sym` and `trans`](../crates/verify/src/lemmas.nk) into substitutions. Replay checks those steps without consulting the search templates. See [tests/equality.nk](../tests/equality.nk).

### Hidden parameters in definitions and calls

| Parameter | Type | Lambda | Argument |
|---|---|---|---|
| Ordinary | `(x : A) -> B` | `(x : A) => body` | `f x` |
| Inferred by unification | `@{x : A} -> B` | `@{x : A} => body` | `f @{x}` |
| Automatic proof or dictionary | `?{x : A} -> B` | `?{x : A} => body` | `f ?{x}` |

A marked lambda or argument consumes **exactly the next parameter**. The
marker must match. An ordinary lambda or argument resumes insertion of
omitted hidden parameters. With an expected function type, lambdas can
omit annotations, rename a binder or use `_` to ignore its name:

```haskell
first : @{a : Type} -> @{b : Type} -> a -> b -> a
first = @{t} => @{_} => (x : t) => y => x

natFirst = first @{Nat}
main = [first 1 True, first @{Nat} 2 "hello", first @{Nat} @{Bool} 3 True,
        natFirst 4 True, natFirst @{Text} 5 "hello"]
```

When inferring a binding that ends at a marked argument, the checker keeps
remaining hidden parameters. Here `natFirst` is still polymorphic in `b`.
A typed hidden lambda needs no separate signature, including in a block:
`id = @{a : Type} => (x : a) => x;`.

`{a : Type} ->` takes a single-field record, while `@{a : Type} ->` takes
an inferred type. To pass a `?{...}` argument explicitly, supply any preceding
`@{...}` arguments first or leave the whole group to inference.

#### Inferring a predicate under a binder

An expected type can determine a whole predicate, not just the type of a
witness. For example, encode propositional existence with a continuation:

```haskell
Exists : @{a : Type} -> (a -> Prop) -> Prop
Exists = p => (r : Prop) -> ((x : a) -> p x -> r) -> r

exists : @{a : Type} -> @{p : a -> Prop} -> (x : a) -> p x -> Exists p
exists = x => h => r => k => k x h

three : Exists @{Nat} (n => n === 3)
three = exists 3 Refl
```

Comparing the two `Exists` types introduces a fresh `x : Nat` on both
sides. The missing `p` must satisfy `p x` equal to `x === 3` for **every**
`x`, so the checker can supply `x => x === 3`. It then checks `Refl` at
`3 === 3`. Changing the witness to `4` fails. The same comparison works
when the dependent function type comes from an argument instead of the
expected result.

This inference rule is limited to a hidden predicate with one ordinary
argument. The argument must be a variable introduced by comparing the two
function types. The proposed body must have no unknowns and must not
capture any other variable outside the predicate's scope. Knowing only
`p 3`, or `p n` at a particular local `n`, does not determine `p`. Supply
`exists @{Nat} @{n => n === 3} 3 Refl` when there is no expected type.

Inference does not change conversion. Transparent aliases and ordinary
definitions, including imported ones, can reduce when comparing types;
record and `Sigma` projections compute when the product is known. A
sealed interface does not expose its implementation for unfolding. Neither
unbounded unfolding nor function eta is assumed. In particular, `q` and
`x => q x` need not be interchangeable as arguments to a type family.
When comparing deferred arguments, a direct predicate parameter of a
known data family takes precedence over a pointwise constraint from a
callback. Replay still checks all arguments in source order.

### Scoped computational dictionaries

A dictionary is a checked value of a named interface. The interface can be a record or a user-defined inductive type.
Unlike a proof, it supplies code that runs. For example, `?{eq : Equal a}`
puts the selected implementation in scope as `eq` so `same` can call its
`equal` method.

```haskell
Equal : Type -> Type
Equal = a => { equal : a -> a -> Bool }

natEqual : Equal Nat
natEqual = { equal = x => y => x == y }

same : @{a : Type} -> ?{eq : Equal a} -> a -> a -> Bool
same = x => y => eq.equal x y

main = [same 2 2, same @{Nat} ?{natEqual} 2 3]
```

`same 2 2` infers `a = Nat` and searches for `Equal Nat`, just like
`same @{Nat} ?{evidence} 2 2` with the type supplied. The same search works in `eq : Equal Nat = evidence;`.
`same @{Nat} ?{natEqual} 2 3` supplies the implementation directly instead.

The same operation can be defined without a signature as
`same = @{a : Type} => ?{eq : Equal a} => eq.equal`. The marker, not the
record type, determines whether to search for a dictionary. No record
methods are automatically defined or exported.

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
`@{a : Type} -> ?{Equal a} -> Equal (List a)` supplies list equality by
recursively requesting element equality. Search is bounded and rejects
cycles and unsolved requirements. See [nested lists and a local alternative](../examples/monads/Equal.nk).
Run [`naktam explain examples/monads/Equal.nk`](usage.md#explain-dictionary-choices)
to see the selected implementations and their prerequisites at each call.
Dictionary resolution does not change the meaning of `==`.

For an indexed dictionary, known indices can determine one unknown uniform
parameter. Its type can be assembled from uniquely resolved prerequisites.
For example, [the collection dictionary](../Std/RecordGadt.nk) transforms
one field from `Build a` to `a` and asks for a dictionary for the remaining
fields. A wide record asks for both halves separately. An ambiguous child
is an error, not a reason to try another parent. The checker passes the
selected dictionaries as ordinary arguments checked again during replay.

#### Record patterns and local methods

A matching lambda can bind just the fields it needs. The checker requires
all listed fields, even unused ones. Other fields are allowed. A pattern
that only binds fields always succeeds, so it needs just one arm:

```haskell
!{ R = "Std/RecordGadt.nk" }
name : @{row : Type} -> ?{R.Has "name" Text row} -> row -> Text
name = \{ { name } => name; }

main = name { count = 42, name = "demo" }
-- "demo"
```

Inside the braces, `name` binds a local of the same name. Use `name = who`
to bind `who` instead, `name = _` to require a field without binding it, or
`user = { name = who }` to look inside another record. An empty pattern `{}`
is invalid, and a label cannot appear twice at the same level. Local names
must be distinct across the entire arm.

To branch on a field, put a constructor pattern after `=`. You can also
match a record inside a constructor:

```haskell
read : { payload : Maybe { value : Nat, active : Bool }, fallback : Nat } -> Nat
read = \{
  { payload = Just { active = True, value = n } } => n;
  { payload = Just { active = False }, fallback } => fallback;
  { payload = Nothing } => 0;
}

main = read { fallback = 5, payload = Just { value = 8, active = False } }
-- 5
```

Arms are tried in order and must cover every possible value. A final `_`
catches all remaining cases. Removing any arm in [this example](../tests/record-patterns.nk)
leaves a case uncovered. A missing **label** is a type error, not a reason
to try the next arm. Constructor matching needs a known product layout. For
an abstract row with `R.Has` evidence, bind the field first as above and
apply a separate matching lambda to its value.

Hidden binders `@{...}` and `?{...}` allow renaming and nested record
bindings but not constructor tests. For example, this is how
[Std.Functor](../Std/Functor.nk) defines its public `map` without `d.map`:

```haskell
!{ F = "Std/Functor.nk" }
map : @{f : Type -> Type} -> ?{F.Functor f} -> @{a : Type} -> @{b : Type}
   -> (a -> b) -> f a -> f b
map = @{_} => ?{{ map }} => map

main = map (x => x + 1) [1, 2]
-- [2, 3]
```

`@{_}` consumes the first parameter. `?{{ map }}` consumes the dictionary
and binds its `map` field, **not** the entire dictionary as `?{map}` would.
The last `map` refers to that local field, not a recursive call. You could
also write `@{_} => ?{{ map = apply }} => apply`. The whole dictionary
remains available to automatic search. A method from a record family can
specialize independently at each use. Nothing else is brought into scope
or exported.

An annotation can go after the pattern, as in
`?{{ equal } : Equal Nat} => equal`. For an ordinary inferred record
parameter use `@{{ x } : { x : Nat }} => x`. In application position
`f ?{{ equal = impl }}` still passes a record value.

#### Opening a record with `{...}`

Use `{...}` instead of `_` to bind **all** the fields of a record locally.
For example, `?{{...}}` here is equivalent to `?{{ pure, bind }}`:

```haskell
step : ?{Monad Maybe} -> Maybe Nat
step = ?{{...}} => bind (pure True) (x => pure 4)

sum : { x : Nat, y : Nat } -> Nat
sum = \{ {...} => x + y; }

main = { result = step, total = sum { x = 2, y = 3 } }
-- { result = Just 4, total = 5 }
```

`@{{...}}` works the same way for an ordinary implicit argument. Just like
other hidden patterns, it consumes exactly one argument. `{...}` is a pattern,
not a value: pass a record or dictionary as usual when calling the function.

Put `...` last in a field list to bind only the **remaining** fields. It
opens one level at a time:

```haskell
score : { user : { points : Nat }, bonus : Nat, factor : Nat } -> Nat
score = \{ { user = {...}, factor = weight, ... } => points * weight + bonus; }
```

The inner `...` binds `points`. The outer `...` binds only `bonus`: `user`
and `factor` were already matched. This also works inside a constructor
like `Just {...}`. See [the runnable examples](../tests/record-rest.nk).

The checker must know the labels, and each opened label must be a valid
local name. On an abstract row, select individual fields with `R.Has`
instead. Two bindings of the same name in one pattern are an error. An
opened name shadows an outer binding only in the body of that arm or
lambda. Qualified references such as `F.map` still refer to the module.
Opening a dictionary does not export its methods or change how the whole
dictionary participates in automatic search.

#### Inductive dictionaries and indexed witnesses

A fully applied user-defined inductive type can be an automatic requirement.
Signed definitions, annotated locals and automatic parameters follow the same
scope rules as record dictionaries. For example, this uses a constructor
and an ordinary matching lambda instead of a record and a projection:

```haskell
Equal : Type -> Type
Equal ::= a => { MkEqual : (a -> a -> Bool) -> Equal a; }

run : @{a : Type} -> Equal a -> a -> a -> Bool
run = \{ MkEqual eq => eq; }

same : @{a : Type} -> ?{d : Equal a} -> a -> a -> Bool
same = run d

nat : Equal Nat
nat = MkEqual (x => y => x == y)
main = [same 1 1, same 2 3]
-- [True, False]
```

Removing `nat` leaves `same 1 1` without an implementation. Search does not
invent a function to pass to `MkEqual`.

For an **indexed** family, search has a final fallback: constructors in this
module or exported by direct imports. Each explicit field must be a recursive
child of the same family. Search matches the constructor result against the
requested type and recursively supplies those children. It rejects ambiguous
choices, including ambiguous prerequisites, and bounds recursion and total work.

The indices must already be known. One uniform parameter of type `Type` may
remain unknown if a unique derivation determines it, as in [typed field
lookup](#records-as-indexed-products). This does not infer a
label, pick a monad, or default a record dictionary's type argument.

#### Computation constructors and families

```haskell
!{ M = "Std/Monad.nk" }

collect : @{m : Type -> Type} -> ?{Monad m} -> @{a : Type}
       -> List (m a) -> m (List a)
collect = xs => M.traverse (x => x) xs

main = collect [Just 1, Just 2]
```

`m a` can be matched against a known application like `Maybe Nat`,
`Build Text` or `State Nat Text` (here `m = State Nat`). Inference does not
invent arbitrary type-level functions. Give an expected type, use
`pure @{Maybe} ?{maybeMonad} 1`, or use a concrete interface like `B.pure`.
The prelude retains the old Build interpretation of otherwise unconstrained
bare `pure` and `bind` calls for compatibility. Generic operations such as
`M.pure` never choose a constructor by searching for a dictionary.

[Monad](../crates/verify/src/monad.nk) is a checked record family. In a type
position `Monad m` denotes `(a : Type) -> (b : Type) -> Monad m a b`.
An implementation takes `a` and `b` and returns a small record of specialized
methods. In a generic function with `?{d : Monad m}`, `d.bind` infers these
type arguments; `(d a b).bind` spells out the specialization. The prelude
supplies `buildMonad` and `maybeMonad`. [State](../examples/monads/State.nk)
implements the same interface entirely in Naktam. `Std.Maybe.andThen` takes
the continuation first; generic `bind` takes the action first.

#### Mapping, folding and traversing

Ask only for the operations a function uses. `F.Functor t` maps a pure
function over `t`; `D.Foldable t` reduces it to one value. `A.Applicative f`
combines independent effects, while `Monad f` also lets the next effect
depend on the previous result. The standard modules export ordinary signed
adapters from `Monad` to `Applicative` and from `Applicative` to `Functor`.
That means a [State](../examples/monads/State.nk) implementation of `Monad`
already works with `F.map` and `A.lift2`. No superclass search is built in.

```haskell
!{ F = "Std/Functor.nk", D = "Std/Foldable.nk", T = "Std/Traversable.nk",
   M = "Std/Algebra.nk" }

main = {
  totals = F.map (D.fold @{Nat} ?{M.sum}) (T.sequence [Just 2, Just 3]),
  choices = T.sequence [[1, 2], [3, 4]],
  product = D.fold @{Nat} ?{M.product} [2, 3],
}
-- { choices = [[1, 3], [1, 4], [2, 3], [2, 4]], product = 6, totals = Just 5 }
```

`T.Traversable t f` names both the container `t` and effect `f` so each
method record stays small. The `List` and `Maybe` implementations require
only `A.Applicative f`. `T.traverse g` visits the elements left to right
and preserves the container shape inside the effect; `T.sequence` is the
case where the elements are already effects. See [validation without a
Monad](../examples/monads/Traversal.nk), which counts errors across all inputs.
`Std.Monad.traverse` keeps its original list-only signature.

`D.foldMap` maps each element to a monoid and combines the results in order,
starting from its identity on an empty container. `D.fold` skips the mapping.
Lists use append with `[]`. For `Nat`, addition and multiplication are both
available from `Std.Algebra`, so choose one explicitly as above or bind
`local : M.Monoid Nat = M.product;` in a block. A `Monoid` also supplies
`Semigroup` through `M.fromMonoid`.

#### Proving laws

A dictionary supplies methods, not a proof that they obey any laws. The
[algebra predicates](../Std/Algebra.nk) and [container laws](../Std/Laws.nk)
are ordinary propositions. A proof concerns the operation or dictionary in
its statement; replacing the dictionary can change what needs to be proved.

```haskell
!{ P = "Std/Laws.nk", F = "Std/Functor.nk", Fn = "Std/Function.nk",
   N = "Std/NatLaws.nk" }

identity : @{a : Type} -> (xs : List a) -> F.map Fn.id xs === xs
identity = xs => P.listMapIdentity xs

swap : (x : Nat) -> (y : Nat) -> x + y === y + x
swap = N.sumCommutative
```

These are proofs for arbitrary inputs, not tests on sample values.
`Std.Laws` proves map identity and composition, applicative identity,
`foldMap` into singleton lists agreeing with `toList`, and traversal with
`Identity` for both `Maybe` and `List`. List append is associative and has
left and right identities, but is not commutative. [Std.NatLaws](../Std/NatLaws.nk)
proves both identities, associativity and commutativity for addition and
multiplication, plus distributivity. Import the proof modules only when needed.

#### Combining proofs

[Std.Logic](../Std/Logic.nk) keeps logical connectives in `Prop`. Use
`both` to prove `And p q`, `first` and `second` to recover either proof,
and `left`, `right` and `cases` for `Or p q`. Implication is just `p -> q`.
`Iff p q` packages both implications. `Not p` is `p -> Void`, shared with
`Std.Decidable`. Use a `Dec p` rather than a proof of `Or p (Not p)` when
the program needs to branch and return data.

[Std.Relation](../Std/Relation.nk) defines `Preorder`, `PartialOrder` and
`Equivalence` over relations returning `Prop`. `on f` compares the results
of applying `f` to two inputs; `onEquivalence f` proves that this is an
equivalence even when `f` is not injective. For natural numbers, `natLe x y`
is the equation `x - y === 0`. Its partial-order proof uses induction on
naturals. `toLe x y` turns a proof of this equation into `x <= y`.

[Std.Reasoning](../Std/Reasoning.nk) lets you name intermediate results.
For a goal `x === z`, `step y` takes `x === y` and `y === z`; `back y`
reverses the first equality. `end z` proves `z === z`. For example:

```haskell
!{ R = "Std/Reasoning.nk", N = "Std/NatLaws.nk" }

rotate : (x : Nat) -> (y : Nat) -> (z : Nat) -> x + y + z === y + z + x
rotate = x => y => z =>
  R.step (x + (y + z)) (N.sumAssociative x y z)
    (R.back (y + z + x) (N.sumCommutative (y + z) x)
      (R.end (y + z + x)))
```

#### Functional law packages

[Std.FunctionalLaws](../Std/FunctionalLaws.nk) groups related proofs about
one selected dictionary. The program supplies the dictionary and its proof
separately. For example, `bindRight` extracts right identity from `MonadLaws`:

```haskell
!{ H = "Std/FunctionalLaws.nk" }

finish : @{m : Type -> Type} -> ?{d : Monad m} -> H.MonadLaws m -> @{a : Type}
      -> (x : m a) -> bind x (pure @{m} ?{d}) === x
finish = laws => x => H.bindRight @{m} ?{d} laws x

finishMaybe : (x : Maybe Nat) -> bind x Just === x
finishMaybe = x => finish @{Maybe} ?{maybeMonad} H.maybeMonadLaws x
```

The library supplies `FunctorLaws` for `List` and all three packages
(`FunctorLaws`, `ApplicativeLaws`, `MonadLaws`) for `Maybe` and `Either e`.
A different implementation
cannot reuse a proof unless its operations satisfy the same statement by
conversion. See [Proofs.nk](../examples/Proofs.nk) for a complete program.

[Std.Compose](../Std/Compose.nk) wraps `f (g a)` as one applicative effect.
[Std.TraversalLaws](../Std/TraversalLaws.nk) compares traversing once with
this effect to traversing twice. `TraversalLaws t f g` packages identity
and composition **for the specified effect pair**. `maybeTraversal` proves
this for `t = Maybe`, `f = Identity` and any applicative `g`. Separately,
`maybeNaturality` proves that a transformation preserving `pure` and `map`
commutes with `Maybe` traversal.

#### Verified algebra

`Std.Verified` packages an operation with its proofs. A `V.VerifiedMonoid a`
is a dependent pair: `fst v` is the `Monoid a` dictionary and `snd v` proves
`V.MonoidLaws (fst v)`. Construct one with `V.verifyMonoid` by supplying the
dictionary, both identities and associativity. Use `V.left`, `V.right` and
`V.associative` to recover the individual laws. For example, the following
proof works for *any* verified monoid, including noncommutative list append:

```haskell
!{ V = "Std/Verified.nk", D = "Std/Foldable.nk" }

insertUnit : @{a : Type} -> (v : V.VerifiedMonoid a) -> (x : a) -> (y : a)
          -> (fst v).combine ((fst v).combine x (fst v).empty) y === (fst v).combine x y
insertUnit = v => x => y => cong (z => (fst v).combine z y) (V.right v x)

main = D.fold @{Nat} ?{fst V.product} [2,3,4]
-- 24
```

[Std.Numeric](../Std/Numeric.nk) keeps the additive and multiplicative
monoids of a `Semiring` separate. `polynomial [2,3,4] 2` evaluates
`2 + 3*2 + 4*2*2`. A `Ring` supplies a semiring and additive inverses.
[Std.NumericLaws](../Std/NumericLaws.nk) proves the semiring laws for `Nat`
and the ring laws for `Bool` with XOR and AND. `AbelianGroup` is a
proposition about a `Group`, not another copy of its operations. Natural
subtraction saturates at zero, so there is no default `Group Nat` for `minus`.

[Std.VerifiedNumeric](../Std/VerifiedNumeric.nk) pairs semiring, ring, group
and abelian group dictionaries with their laws. Its projections carry the
proofs along: `V.group (V.additiveGroup V.bits)` gives the verified XOR group.
`cancelLeft`, `cancelRight` and `inverseTwice` work for any verified group,
without assuming commutativity. For a fold, `V.additive V.nat` and
`V.multiplicative V.nat` select the verified sum and product monoids.

#### Decisions and bounded positions

`Std.Order.same` gives a `Bool` using an `Eq` dictionary. An `Ord` dictionary
also supplies `Eq` by testing whether `compare` returns `Equal`. Neither
changes `==` nor proves a propositional equality. For the latter, use
`Std.Decidable.decide x y`: `Yes eq` contains `x === y`, and `No refute`
contains a function from `x === y` to a contradiction. There are `DecEq`
implementations for `Bool`, `Nat` and `Maybe a` given `DecEq a`.

A `Fin n` represents one of the positions `0` through `n - 1`. `FZ` is zero
and `FS` advances one position. `Fin 0` has no constructor. `F.fromNat n k`
checks a dynamic position, returning `Nothing` if `k` is out of bounds.
`V.index` and `V.replace` need no fallback; `V.indexReplace` proves that
reading the same position returns the replacement. See [checked indexing
and vector reindexing](../examples/CheckedIndex.nk) for both kinds of check.

[Std.FinLaws](../Std/FinLaws.nk) proves that `fromNat n (toNat i)` returns
`Just i`, that `toNat i + 1 <= n`, and that `toNat` is injective at a fixed
bound. Importing it also makes `DecEq (Fin n)` available. [Std.VecLaws](../Std/VecLaws.nk)
proves map identity and composition, that indexing commutes with mapping,
that mapping distributes over append, and that conversion to lists preserves
both map and append.

#### Verified sorting

Use `Sort.sort` for a sorted list of naturals. Use `Sort.verified` when
later code needs both the result and a proof about it:

```haskell
!{ Sort = "Std/Sort.nk", P = "Std/Permutation.nk", R = "Std/Relation.nk",
   L = "Std/List.nk" }

sameLength : (xs : List Nat) -> L.length xs === L.length (fst (Sort.verified xs))
sameLength = xs => P.length xs (fst (Sort.verified xs))
  (Sort.resultPermutation R.natLe xs (Sort.verified xs))

main = fst (Sort.verified [3, 1, 3, 2])
-- [1, 2, 3, 3]
```

[Std.Subset](../Std/Subset.nk) uses `Sigma` to pair a value with evidence
that it satisfies a predicate. `make` requires an explicit proof, `check`
uses a decision procedure and returns `Nothing` on failure, and `map` requires
a proof that its function preserves the requested property. Use `fst` for
the value and `snd` for its proof.

For `result = Sort.verified xs`, the predicate `Sort.Correct R.natLe xs`
requires two facts about `fst result`:

- `Sort.resultSorted R.natLe xs result` proves that every adjacent pair is
  ordered. `Sorted.pairwise` upgrades this to every earlier/later pair given
  transitivity, for example `R.leTrans` for natural numbers.
- `Sort.resultPermutation R.natLe xs result` proves the output is a
  permutation of the input. [Std.Permutation](../Std/Permutation.nk) builds
  this relation from reflexivity, prefixing, adjacent swaps and composition.
  `countPreserved` proves that **any** Boolean predicate matches the same
  number of elements before and after sorting. No equality test on the
  elements is required.

`Sort.sortBy le compare` and `Sort.verifiedBy le compare` work on arbitrary
items. Unlike a Boolean comparator, `compare x y` supplies `Before` with a
proof of `le x y` or `After` with a proof of `le y x`. The [job scheduling
example](../examples/VerifiedSort.nk) compares priorities but proves a
permutation of whole records. The right fold inserts each job before equal
priorities when using `Sorted.compareNat`, preserving input order on ties.
The certificate covers order and permutation, not stability. This is
insertion sort with quadratic worst-case work.

[Std.MergeSort](../Std/MergeSort.nk) provides the same `sort`, `sortBy`,
`verified` and `verifiedBy` interface and the **same certificate type**. To
switch algorithms in either example, change only the import to
`Sort = "Std/MergeSort.nk"`. Each singleton enters a row of slots like a
binary counter: two occupied runs of equal size merge and carry into the next
slot. The final fold merges the remaining runs. This uses O(n log n)
comparisons in the worst case; the proof covers order and permutation, not a
runtime bound or stability.

[Std.Merge](../Std/Merge.nk) also works independently. `mergeBy le cmp xs ys`
uses the sum of the input lengths as its recursion budget. Each comparison
consumes a head, and `ordered` proves that this budget suffices for two sorted
inputs. `permutation` relates the result to `List.append xs ys` even if neither
input is sorted.

#### Membership and sets

[Std.ListMembership](../Std/ListMembership.nk) defines `Elem x xs` for any
list, independently of the manifest predicate `Member`. `here` proves a match
at the head and `there` carries a proof from the tail. Only `decide` and the
Boolean `contains` require `DecEq`. `Included` and `Disjoint` are statements
about all elements; `Unique` excludes each head from its tail.

[Std.Set](../Std/Set.nk) pairs a list with a proof of `Unique`. `fromList`
folds from the right, retaining the last occurrence of each item. `elemInsert`,
`elemFromList` and `elemUnion` state exactly which items occur in the result.
`Same s t` means each element belongs to `s` if and only if it belongs to `t`.
Union is associative, commutative and idempotent under `Same`, with `empty` as
both left and right identity. These are not equalities of enumeration order.
[Std.SetLaws](../Std/SetLaws.nk) proves that `Same` is an equivalence, that
union respects this equivalence, and that permuting a list before `fromList`
does not change the resulting set.

```haskell
!{ S = "Std/Set.nk" }

commute : (s : S.Set Nat) -> (t : S.Set Nat) -> S.Same (S.union s t) (S.union t s)
commute = s => t => S.unionCommutative @{Nat} ?{S.natEq} s t

main = S.toList (S.union (S.fromList [3,1,1]) (S.fromList [2,3]))
-- [1, 2, 3]
```

#### Trees and immutable maps

[Std.BinaryTree](../Std/BinaryTree.nk) provides `Empty` and `Node left x right`.
The generic `Foldable` and `Traversable` implementations visit the left tree,
then the node, then the right tree. `sizeMap` proves that mapping preserves
size; `mirrorTwice` proves that mirroring twice restores the entire tree.

[Std.Map](../Std/Map.nk) is an immutable collection, separate from the
manifest-indexed `KnownMap` used for build inputs. Insertion and removal
prepend an update, sharing the previous map. Lookup uses `DecEq` and takes
linear time in the number of updates. A deletion hides all earlier values
at that key. The lookup laws cover both the updated key and keys proved
distinct from it.

```haskell
!{ M = "Std/Map.nk" }

old = M.insert 1 "first" M.empty
new = M.insert 1 "second" old
main = [M.lookup 1 old, M.lookup 1 new, M.lookup 1 (M.remove 1 new)]
-- [Just "first", Just "second", Nothing]
```

Two other immutable collections use **natural keys** and arbitrary values.
[Std.StrictOrder](../Std/StrictOrder.nk) compares keys with proofs of strict
inequality or equality. In both collections, inserting an existing key replaces
its value, and `lookupInsert` proves that a lookup at the inserted key returns
`Just` of the new value.

- [Std.SortedMap](../Std/SortedMap.nk) stores entries in strictly increasing
  key order. `uniqueKeys` derives `ListMembership.Unique` from the ordering.
- [Std.BinarySearchTree](../Std/BinarySearchTree.nk) requires every key in the
  left subtree to be smaller than the root key and every key in the right
  subtree to be larger, recursively. `Has i x tree` describes occurrence
  anywhere, without running a search. `lookupSound` proves a returned entry
  occurs; `lookupComplete` proves the converse. The tree is not balanced, and
  the evaluator can visit both subtrees when computing recursive arguments.

See [verified collections](../examples/VerifiedCollections.nk) for a client
using these proofs alongside sets and merge sort.

#### Induction by a measure

[Std.WellFounded](../Std/WellFounded.nk) proves strong induction for naturals
and lifts it to any `measure : a -> Nat`. With `W.By measure` the induction
step may use the hypothesis at **any** input with a provably smaller measure.
For example, `W.measureWF L.length` supports induction on shorter lists,
not only the immediate tail.

```haskell
!{ W = "Std/WellFounded.nk", L = "Std/List.nk" }

byLength : @{a : Type} -> (p : List a -> Prop)
        -> ((xs : List a) -> ((ys : List a) -> W.By L.length ys xs -> p ys) -> p xs)
        -> (xs : List a) -> p xs
byLength = p => step => W.induction (W.By L.length) (W.measureWF L.length) p step
```

`Accessible` lives in `Prop`: this principle produces proofs, not executable
recursion on an arbitrary well-founded relation. Programs still use structural
recursion, for example on the merge budget or the list of slots.

#### Optional values with Maybe

`Maybe a`, `Just x` and `Nothing` are in the prelude. No import is needed to
construct, match or bind them. `foldMaybe fallback f` handles the missing
case first and applies `f` to a present value. [Std.Maybe](../Std/Maybe.nk)
exports this operation as `maybe` and provides list conversions and filters.

```haskell
!{ M = "Std/Maybe.nk" }

predecessor : Nat -> Maybe Nat
predecessor = \{ NatZero => Nothing; NatSucc n => Just n; }

main = { first = M.fromMaybe 7 (predecessor 0),
         values = M.mapMaybe predecessor [0, 2, 1, 0, 2] }
-- { first = 7, values = [1, 0, 1] }
```

`mapMaybe f xs` keeps only successful results, in input order. In contrast,
`Traversable.traverse f xs` returns `Nothing` if any result is missing.
[Std.MaybeLaws](../Std/MaybeLaws.nk) proves that `mapMaybe f xs` equals
`catMaybes (List.map f xs)` and that two `mapMaybe` passes fuse into one
using `andThen`. It also proves both identities and associativity for
left-biased choice. Choice is not commutative: the first `Just` wins.

#### Choice, containers and effects

- `Std.Alternative.choice` takes the first `Just` for `Maybe` and concatenates
  lists in order for lists. `orElse` combines values; it does not make the
  evaluator lazy.
- `Std.Either` maps, binds, folds and traverses the `Right` side. `Left`
  carries an error. To transform both sides with `Std.Bifunctor`, pass the
  binary type constructor explicitly: `B.bimap E.Either onError onValue result`.
  [Std.EitherLaws](../Std/EitherLaws.nk) proves the `bimap` identity and
  composition laws, and `toMaybe (fromMaybe err x) === x`. The converse need
  not hold: `toMaybe` discards the payload of a `Left`.
- `Std.NonEmpty.More x xs` stores a head and a list tail. Its `fold` needs
  only a `Semigroup`, not a default for an empty input.
- [Reader, Writer and State](../examples/monads/Effects.nk) use ordinary
  monadic blocks. `Reader.local` scopes an environment change, `Writer`
  combines logs with a `Monoid`, and `State.put` and `State.modify` return
  the previous state. These are pure values, not staged IO.

### Using equality proofs

Given `xy : x === y`, choose the family that should change. `rewrite` moves a proof between propositions; `transport` moves a value between types. Both go from the left endpoint to the right.

```haskell
positive : @{m : Nat} -> @{n : Nat} -> (m === n) -> (m > 0) -> n > 0
positive = eq => h => rewrite (k => k > 0) eq h

-- With Vec from tests/transport.nk:
reindex : @{a : Type} -> @{m : Nat} -> @{n : Nat} -> (m === n) -> Vec a m -> Vec a n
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
  Cons : @{n : Nat} -> a -> Vec a n -> Vec a (n + 1);
}
```

With `Vec ::= { ... }` instead, both arguments would be indices and each constructor would need to bind its own `a`. This changes which arguments the generated recursion and induction rules can vary over.

Each data declaration exposes three eliminators, with handlers in constructor order. The fold is a checked constant-motive adapter over the recursor. `foldTree` replaces recursive children with their folded results. `recTree` takes a type-valued motive and `inductTree` takes a proposition-valued motive; their handlers receive original fields followed by one recursive result per recursive field. The scrutinee comes last. For indexed families the motive also takes the indices. Inspect the inferred signatures with `naktam types FILE`.

A matching lambda inside another expression can itself return a proof.
The checker chooses the eliminator for the **match's result**, not the
enclosing definition. For example, this [decision procedure](../tests/decision-proofs.nk)
inspects a data tag and returns a proof of a local proposition `p`:

```haskell
applied : (p : Prop) -> Dec p -> ((p -> Void) -> Void) -> p
applied = p => d => nn => (\{ Yes h => h; No nh => nn nh p; }) d
```

Here `Dec p` is data in `Type`, with `p` a fixed parameter. This does not
permit pattern matching on a proof to recover computational data. For
families with a varying index, a direct matching lambda can abstract the
index and dependent arguments that an embedded match cannot generalize.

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

[Lowering](../crates/verify/src/lower.rs) compiles ordered patterns to eliminators where possible. A call on an immediate child uses the corresponding recursor hypothesis. For deeper calls the recursor can carry a GADT record of delayed results at the required paths. Each field can have a different type: for example, a function returning `D n` can use a grandchild's result at the grandchild's own index. See [nested calls with changing arguments](../tests/descent.nk) and [dependent results](../tests/dependent-descent.nk).

[Deep proofs](../tests/proof-descent.nk) can use the same history while staying in `Prop`: the induction hypothesis passes its proof record to a consumer, rather than returning data. [Multiple indices](../tests/offsets.nk) can be packaged together and transported one at a time.

[Vector](../Std/Vec.nk) `head` and `tail` use the same source patterns as before. Lowering supplies a proof that the length is a successor, rules out `Nil` with a [checked contradiction](../crates/verify/src/index.nk), and transports the tail to the requested length. These are ordinary checked terms, not new kernel rules. A match that cannot be lowered is rejected.

Coverage excludes only constructors with provably incompatible indices. The checker can recover an index from `n + 1` but will not infer `n = k` from `n - 1 = k - 1`: both `0` and `1` subtract to `0` here. During normalization, a nested match that cannot yet be decided stays unevaluated rather than falling through to a wildcard.

### Records as indexed products

Ordinary record types and literals use [checked indexed products](../crates/verify/src/product.nk).
You don't need an import to construct a record or to select or bind its fields.

In a literal or final export record, `{a}` means `{a = a}`: the field
gets its value from the variable of the same name. Mix shorthand with
explicit fields when you need to rename a value or compute one:

```haskell
name = "demo"
count = 42
main = { name, count, next = count + 1 }
-- { count = 42, name = "demo", next = 43 }
```

Each value refers to the surrounding scope, not the other fields. Use `(a)`
to group a single name. Semicolons mark blocks: `{ a = 1; a }` returns `1`,
while `{ a = 1; {a} }` returns `{ a = 1 }`.

The checker sorts labels, so these two records have the same type and value:

```haskell
left = { name = "demo", count = 42 }
right : { count : Nat, name : Text }
right = insert "name" "demo" { count = 42 }
same : left === right
same = Refl
main = (\{ { count } => count; }) left
-- 42
```

[Std.RecordGadt](../Std/RecordGadt.nk) and [Std.Record](../Std/Record.nk)
expose the row type and operations for generic code. For example, the following
constructs the same two-field record one cell at a time:

```haskell
!{ R = "Std/RecordGadt.nk" }
base = R.insert "name" "demo" R.empty
row = R.insert "count" 42 base
main = R.get "name" row
-- "demo"
```

The payload type is `R.Cell "count" Nat (R.Cell "name" Text R.End)`.
The checker inserts `R.There R.Here` and infers `Text`: `There` skips the
`count` cell and `Here` selects `name`. A path is computational data, not an
erased proof. To provide it yourself, use `R.get "name" ?{R.There R.Here} row`
or `R.getAt "name" (R.There R.Here) row`. In contrast, `insert` asks for a
proof of `Fresh` against the row's list of labels. The module keeps the row constructor private so
clients cannot supply a different list for the same payload.

`getNew` proves that reading the new first cell returns the inserted value.
`getOld` proves that adding `There` to an existing path preserves its result.
For an abstract payload `r`, [the example](../examples/RecordGadt.nk) takes
`?{R.Path "name" Text r}` and calls `R.get "name" row`. Its callers can use
different layouts without writing either path. `insert` always prepends a
cell, so different insertion orders still give different types.

#### Open rows: require a field without naming the layout

Use `R.Has` when a function only needs to read or update existing fields.
The last argument is the **whole row type**, not its payload:

```haskell
!{ R = "Std/RecordGadt.nk" }

name : @{row : Type} -> ?{R.Has "name" Text row} -> row -> Text
name = R.view "name"

rename : @{row : Type} -> ?{R.Has "name" Text row} -> Text -> row -> row
rename = R.put "name"

base = R.insert "name" "demo" R.empty
original = R.insert "count" 42 base
changed = rename "new" original
main = [name base, name original, name changed]
-- ["demo", "demo", "new"]
```

`rename` returns the same type it received, so `R.view "count" changed`
still has type `Nat` and returns `42`. `put` cannot insert a missing field
or change its type. The exported `byPath` implementation constructs `Has`
from a `Path` for a `Row`; the checker finds that path at the call site.
For a known layout, `r.name` and the `name` binding in
`\{ { name } => name; }` elaborate to checked product projections, even
across module boundaries. For an abstract `row`, directly import the row
library and provide `?{R.Has "name" Text row}`. The checker then uses the
same reader as `R.view "name" r`. A transitive import or an unrelated local
function called `view` does not make an abstract field available.

Three checked laws apply to an arbitrary row with the required field:
`viewPut` reads back the written value, `putView` writes back the current
value without changing the row, and `putPut` says only the last write matters.

[OpenRecord](../examples/OpenRecord.nk) combines two `Has` requirements to
read `name` and `version`. Adding a field, unlike updating one, changes the
row type. `withVersion` therefore still names the label list and payload and
requires `Fresh`. The example proves that the extension preserves `name`
without knowing its position or the other fields.

#### A shared layout, independent of insertion order

[RecordLayout](../examples/RecordLayout.nk) separates adding fields from
choosing their final order. `finish` takes the layout as its first implicit
argument. Supply it with `@{...}` or let the expected row type determine it:

```haskell
!{ R = "Std/RecordGadt.nk", L = "Std/List.nk" }
left = R.add "name" "demo" (R.add "count" 42 R.start)
right = R.add "count" 42 (R.add "name" "demo" R.start)

row = R.finish @{["count", "name"]} left
rows = [row, R.finish right]

same : row === R.finish right
same = Refl

main = L.map (R.get "name") rows
-- ["demo", "demo"]
```

`left` and `right` have different builder types. Each `R.Builder keys f`
stores a function `(k : Text) -> f k`, where `f` computes the type at a label.
`R.lookup "name" right` needs a membership witness `R.At "name" keys`;
for concrete keys the checker supplies `First` or a chain of `Next` steps.
`add` requires a fresh key. `finish` checks that the layout contains each
builder label exactly once, then builds the cells in that order. Only the
result of applying `f` to each label remains in the product type, not `f`
itself. That is why both rows fit in one list and `Refl` checks.

`addNew` and `addOld` prove the lookup laws for a new and a distinct existing
key. For an abstract label they take evidence of the Boolean comparison;
for literal labels it computes. `finishAt` turns a position in the layout
into a typed path and proves that reading the finished row agrees with
looking up the same key in the builder.

The layout of a literal depends on its sorted field names, not the source
order. To keep large records shallow, the checker splits rows of more than
eight fields into halves, recursively. `R.get` and `R.put` can follow paths
into either half and skip proof fields. `R.insert` always prepends, and
`finish` produces a linear product in the explicitly chosen order, not a
sorted or balanced literal. Without a layout or an expected row type,
`finish` cannot infer an order.

#### Encoding record fields

`R.fields Target row` gives `List { key : Text, value : Target }` in layout
order. The target need not be text. Supply one checked `R.Encode Source Target`
dictionary per field type, not a second list of field names:

```haskell
!{ R = "Std/RecordGadt.nk", T = "Std/Text.nk" }

count : R.Encode Nat Text
count = { encode = T.decimal }
flag : R.Encode Bool Text
flag = { encode = \{ True => "yes"; False => "no"; } }

main = R.fields Text { width = 80, enabled = True }
-- [{ key = "enabled", value = "yes" }, { key = "width", value = "80" }]
```

`R.Fields Target payload` combines these dictionaries for cells and both
halves of wide rows. There is no default for proof fields or unsupported
values. To handle nested rows, define an encoder for `R.Row ks payload`
requiring `?{R.Fields Target payload}` and combine the result of `R.fields`
into a single target value. A library wrapping the operation can re-export
`fieldsEnd`, `fieldsCell` and `fieldsFork` alongside its encoders so callers
do not need a second direct import for dictionary resolution.

#### Checked record defaults

[Std.Defaults](../Std/Defaults.nk) accepts partial records without changing
record syntax or making fields nullable. For a complete base use `D.apply`:

```haskell
!{ D = "Std/Defaults.nk" }
base = { flags = ["-O2"], parallel = True }
main = D.apply base { flags = [] }
-- { flags = [], parallel = True }
```

For concrete records this behaves like `override`. Its advantage is that
you can pass `?{D.Complete base input base}` through a generic function
without knowing which fields `input` will contain.

When two callers supply independent patches, merge them **before** filling
defaults. This makes conflicting choices a type-checking error rather than
giving the last caller precedence:

```haskell
!{ D = "Std/Defaults.nk", C = "Std/C.nk" }
optimization = { flags = ["-O2"] }
dialect = { standard = C.GNU11 }
main = D.apply C.defaults (merge optimization dialect)
```

`merge` checks for overlapping labels, even when their values are identical.
`D.apply` then checks the combined patch against the base. The example keeps
the default `definitions` and replaces `flags` as a whole. If multiple
policies contribute switches, [merge typed choices first](../BUILD.md#compiling-and-linking)
and render the flag list only after checking them.

Use `D.complete` when some fields **must** come from the caller. Give the
result a type (here `Options`); it is the schema, not an inferred union.

```haskell
!{ D = "Std/Defaults.nk" }
Defaults : Type
Defaults = { flags : List Text, parallel : Bool }
Options : Type
Options = { name : Text, flags : List Text, parallel : Bool }
defaults : Defaults
defaults = { flags = ["-O2"], parallel = True }

configure : @{input : Type} -> ?{D.Complete Defaults input Options}
         -> input -> Options
configure = input => D.complete defaults input

main = configure { name = "hello", parallel = False }
-- { flags = ["-O2"], name = "hello", parallel = False }
```

* Every default and input label must exist in the result at the declared
  type. A bad default is rejected even if the caller overrides it.
* Every field absent from the defaults is required in the input. Explicit
  input wins, regardless of source order. The result is an ordinary record.
* Literal patches get field types from the schema, including callbacks and
  empty lists. Computed inputs work too; annotate an ambiguous value at its
  definition. The language server suggests omitted fields with their types
  and marks them required or optional. A generic function must carry the
  constraint until the layouts are known. If a later dictionary depends on
  the inferred type of a supplied field, put `Complete` before it.

Both operations replace whole fields. For a **complete** base use `D.deep`
to patch nested records recursively. Lists are replaced, never appended:

```haskell
!{ D = "Std/Defaults.nk" }
base = { editor = { width = 80, wrap = False }, files = ["a"] }
main = D.deep base { editor = { width = 100 }, files = ["b"] }
-- { editor = { width = 100, wrap = False }, files = ["b"] }
```

The generic constraint for this operation is `?{D.Deep base input}`.
None of these operations validates domain-specific rules such as "at least
one command or event". The library consuming the record owns that policy.

See the [platform-specific builder](../examples/defaults/Package.nk) and
[client](../examples/defaults/main.nk). Inspect it offline with symbolic
bindings (none of these paths needs to exist):

```sh
naktam graph examples/defaults/main.nk \
  gcc=drv:/nix/store/gcc.drv^bin clang=drv:/nix/store/clang.drv^bin \
  source=store:/nix/store/source
```

The default and alias share a producer. The default uses the
overridden compiler; only the ARM node uses the original compiler. This
changes dependency edges, not the declared input interface or lockfile.

For [scale measurements](../examples/defaults/README.md), run the ignored
release test `defaults_scale`. It checks all output values at each width.

#### Exact indexes for structured text keys

`Std.TextIndex.key` encodes a list of **plain text** components injectively as a
base-257 natural: UTF-8 bytes are digits 0 through 255 and 256 terminates a
component. Thus `[]`, `[""]`, `["a", ""]` and `["a"]` remain different
without delimiters, escaping conventions or hash collisions. `groupBy`
partitions the key range into a reusable lookup tree. Equal keys retain all
values in input order; a depth bound falls back to an exact leaf scan.
The index never inspects the values and accepts contextual symbolic values.

When the caller needs one result per key rather than random access, use
`mapGroups project f rows`. It passes `f` the last row for a key and **all**
its rows in source order, including that last row. Results follow the order
of the last occurrences, not the numeric order of the packed keys. For
example, `b` precedes `a` in this result:

```haskell
!{ I = "Std/TextIndex.nk", T = "Std/Text.nk" }
main = I.mapGroups (s => I.key [s]) (last => group => T.join "+" group) ["a", "b", "a"]
-- ["b", "a+a"]
```

The projection supplies the only equality test. A row can carry a function
or a typed reference. `mapGroups` keeps duplicates within groups; it does
not silently resolve conflicts such as two requests for one export name.

This is a library option for stable structural keys, not a replacement for
`Std.Map` with an arbitrary `DecEq` instance. A producer-plan stress test
indexes composite option, mode and mapping keys without changing emission
order. See [the Neovim measurement](../../naktam-neovim/LANGUAGE.md).

#### Adding a field at an abstract key

`R.Has` lets `name` read an existing field. To insert a new field, `putSeven`
requires `R.Fresh key ks` as evidence that the label list `ks` does not
already contain `key`. The result type includes the new label and cell:

```haskell
!{ R = "Std/Record.nk" }

name : @{row : Type} -> ?{R.Has "name" Text row} -> row -> Text
name = r => r.name

putSeven : @{ks : List Text} -> @{r : Type} -> (key : Text) -> ?{R.Fresh key ks}
         -> R.Row ks r -> R.Row (listCons key ks) (R.Cell key Nat r)
putSeven = key => row => R.insert key 7 row

main = name (putSeven "count" { name = "demo" })
-- "demo"
```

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
| [Std.List](../Std/List.nk) | `map`, `filter`, `foldLeft`, `append`, `concat`, `reverse`, `sum`, `head` returning `Maybe` |
| [Std.Text](../Std/Text.nk) | `join` preserves reference context and empty fields; `decimal` uses compact division and a bounded fast path |
| [Std.TextIndex](../Std/TextIndex.nk) | Exact component-list keys, `groupBy`/`lookup` and `mapGroups` |
| [Std.ListLaws](../Std/ListLaws.nk) | `lengthMap`, `lengthAppend`, `reverseReverse`, `appendAssociative`, `filterAppend`, `foldAppend` |
| [Std.ListMembership](../Std/ListMembership.nk) | `Elem`, `here`, `there`, `decide`, `contains`, `Included`, `Disjoint`, `Unique` |
| [Std.Set](../Std/Set.nk) | `Set`, `insert`, `fromList`, `contains`, `union`, `elemUnion`, `Same`, `unionCommutative` |
| [Std.SetLaws](../Std/SetLaws.nk) | `equivalence`, `unionCongruence`, `fromListPermutation` |
| [Std.Subset](../Std/Subset.nk) | `Subset`, `make`, `check`, `map` |
| [Std.Permutation](../Std/Permutation.nk) | `Permutation`, `cons`, `swap`, `compose`, `inverse`, `included`, `move`, `prefix`, `suffix`, `fold`, `length`, `countPreserved` |
| [Std.Sorted](../Std/Sorted.nk) | `Sorted`, `Pairwise`, `pairwise`, `Compare`, `compareNat`, `Before`, `After` |
| [Std.Sort](../Std/Sort.nk) | `sort`, `sortBy`, `verified`, `verifiedBy`, `resultSorted`, `resultPermutation` |
| [Std.Merge](../Std/Merge.nk) | `merge`, `mergeBy`, `ordered`, `permutation` |
| [Std.MergeSort](../Std/MergeSort.nk) | `sort`, `sortBy`, `verified`, `verifiedBy`, `resultSorted`, `resultPermutation` |
| [Std.BinaryTree](../Std/BinaryTree.nk) | `Tree`, `Empty`, `Node`, `foldTree`, `toList`, `mirror`, `mirrorTwice`, `sizeMap` |
| [Std.KnownMap](../Std/KnownMap.nk) | `replace` at a proven key, `lookup` at any key |
| [Std.Map](../Std/Map.nk) | `Map`, `empty`, `insert`, `remove`, `lookup`, `map`, `lookupInsert`, `lookupRemoveOther` |
| [Std.StrictOrder](../Std/StrictOrder.nk) | `Comparison`, `compare`, `Smaller`, `chain`, `irrefl` |
| [Std.SortedMap](../Std/SortedMap.nk) | `Map`, `empty`, `insert`, `lookup`, `toList`, `uniqueKeys`, `lookupInsert` |
| [Std.BinarySearchTree](../Std/BinarySearchTree.nk) | `BST`, `insert`, `lookup`, `Has`, `lookupSound`, `lookupComplete`, `lookupInsert` |
| [Std.WellFounded](../Std/WellFounded.nk) | `Accessible`, `WellFounded`, `induction`, `Smaller`, `By`, `measureWF` |
| [Std.Function](../Std/Function.nk) | `id`, `const`, `compose`, `flip` |
| [Std.Algebra](../Std/Algebra.nk) | `Semigroup`, `Monoid`, `combine`, `empty`, `sum`, `product`, `Associative`, `Commutative` |
| [Std.Functor](../Std/Functor.nk) | `Functor`, `map`, `replace`, `fromApplicative` |
| [Std.Applicative](../Std/Applicative.nk) | `Applicative`, `pure`, `apply`, `map`, `lift2`, `fromMonad` |
| [Std.Foldable](../Std/Foldable.nk) | `Foldable`, `foldRight`, `foldLeft`, `foldMap`, `fold`, `toList`, `length` |
| [Std.Traversable](../Std/Traversable.nk) | `Traversable`, `traverse`, `sequence` |
| [Std.Identity](../Std/Identity.nk) | `Identity`, `Id`, `run`, `identityMonad` |
| [Std.Logic](../Std/Logic.nk) | `And`, `Or`, `Iff`, `Not`, `Void`, `cases`, `contradiction`, `contrapose` |
| [Std.Relation](../Std/Relation.nk) | `Reflexive`, `Symmetric`, `Transitive`, `Antisymmetric`, `Equivalence`, `Preorder`, `PartialOrder`, `natPartialOrder` |
| [Std.Reasoning](../Std/Reasoning.nk) | `step`, `back`, `end`, `via`, `under`, `cong2` |
| [Std.FunctionalLaws](../Std/FunctionalLaws.nk) | `FunctorLaws`, `ApplicativeLaws`, `MonadLaws`, `mapIdentity`, `bindRight` |
| [Std.Compose](../Std/Compose.nk) | `Compose`, `Wrap`, `run`, `composed` |
| [Std.TraversalLaws](../Std/TraversalLaws.nk) | `TraversalLaws`, `TraverseComposition`, `maybeTraversal`, `maybeNaturality` |
| [Std.FinLaws](../Std/FinLaws.nk) | `roundTrip`, `atBound`, `bounded`, `injective`, `finEq` |
| [Std.VecLaws](../Std/VecLaws.nk) | `mapIdentity`, `mapComposition`, `indexMap`, `mapAppend`, `toListMap`, `toListAppend` |
| [Std.Laws](../Std/Laws.nk) | `MapIdentity`, `MapComposition`, `ApplyIdentity`, `FoldMapList`, `TraverseIdentity`, `appendAssociative` |
| [Std.NatLaws](../Std/NatLaws.nk) | `sumCommutative`, `productAssociative`, `productRight`, `mulAdd` |
| [Std.Monad](../Std/Monad.nk) | `Monad`, `buildMonad`, `maybeMonad`, `pure`, `bind`, `map`, `apply`, `then`, `sequence`, `traverse`, `forEach` |
| [Std.Maybe](../Std/Maybe.nk) | `maybe`, `fromMaybe`, `isJust`, `isNothing`, `map`, `andThen`, `maybeToList`, `listToMaybe`, `catMaybes`, `mapMaybe` |
| [Std.MaybeLaws](../Std/MaybeLaws.nk) | `roundTrip`, `catMap`, `mapMaybeFusion`, `choiceAssociative`, `functor`, `applicative`, `monad` |
| [Std.Alternative](../Std/Alternative.nk) | `Alternative`, `empty`, `orElse`, `choice`, `optional` |
| [Std.Bifunctor](../Std/Bifunctor.nk) | `Bifunctor`, `bimap`, `first`, `second` |
| [Std.Either](../Std/Either.nk) | `Either`, `Left`, `Right`, `either`, `toMaybe`, `fromMaybe`, `swap`, `lefts`, `rights` |
| [Std.EitherLaws](../Std/EitherLaws.nk) | `roundTrip`, `swapTwice`, `bimapIdentity`, `bimapComposition`, `functor`, `applicative`, `monad` |
| [Std.NonEmpty](../Std/NonEmpty.nk) | `NonEmpty`, `More`, `head`, `tail`, `fold`, `fromList`, `roundTrip` |
| [Std.Order](../Std/Order.nk) | `Eq`, `Ord`, `Ordering`, `same`, `compare`, `min`, `max` |
| [Std.Decidable](../Std/Decidable.nk) | `Dec`, `Yes`, `No`, `Not`, `DecEq`, `decide`, `zero`, `isYes` |
| [Std.Fin](../Std/Fin.nk) | `Fin`, `FZ`, `FS`, `fromNat`, `toNat`, `weaken`, `weakenValue` |
| [Std.Vec](../Std/Vec.nk) | `Vec`, `Nil`, `Cons`, `singleton`, `map`, `head`, `tail`, `toList`, `reindex`, `index`, `replace`, `indexReplace`, `zipWith`, `append` |
| [Std.Verified](../Std/Verified.nk) | `VerifiedMonoid`, `verifyMonoid`, `left`, `right`, `associative`, `sum`, `product`, `list` |
| [Std.Numeric](../Std/Numeric.nk) | `Semiring`, `Group`, `Ring`, `plus`, `times`, `minus`, `power`, `polynomial` |
| [Std.NumericLaws](../Std/NumericLaws.nk) | `SemiringLaws`, `GroupLaws`, `AbelianGroup`, `RingLaws`, `natSemiring`, `xorGroup`, `bitRing` |
| [Std.VerifiedNumeric](../Std/VerifiedNumeric.nk) | `VerifiedGroup`, `VerifiedAbelianGroup`, `VerifiedSemiring`, `VerifiedRing`, `cancelLeft`, `cancelRight`, `inverseTwice` |
| [Std.Reader](../Std/Reader.nk) | `Reader`, `ask`, `asks`, `local`, `run` |
| [Std.Writer](../Std/Writer.nk) | `Writer`, `write`, `listen`, `censor` |
| [Std.State](../Std/State.nk) | `State`, `get`, `put`, `modify`, `run` |
| [Std.Equality](../Std/Equality.nk) | `refl`, `join`, `cong2`, `applyAt` |
| [Std.Record](../Std/Record.nk) | GADT-backed `name`, `version`, `withField`, `withVersion`, `view`, `put` |
| [Std.RecordGadt](../Std/RecordGadt.nk) | `Row`, `Path`, `empty`, `insert`, `get`, `getAt`, `Has`, `view`, `put`, `Builder`, `start`, `add`, `lookup`, `finish`, `Encode`, `Fields`, `fields` |
| [Std.Platform](../Std/Platform.nk) | `Linux`, `X86_64`, `AArch64`, `system` |
| [Std.Bytes](../Std/Bytes.nk) | `Bytes`, `empty`, `fromOctets`, `toOctets`, `length`, `append`, `slice`, `encodeUtf8`, `decodeUtf8`, `read`, `persist` |
| [Std.Codec](../Std/Codec.nk) | `Codec`, `binary`, `text`, `natural`, `list`, `encode`, `decode` |
| [Std.Permission](../Std/Permission.nk) | `Effects`, `none`, `build`, `join` |
| [Std.Scope](../Std/Scope.nk) | `Environment`, `Workspace`, `Unit` (workspace implementation) |
| [Std.Operation](../Std/Operation.nk) | Inspectable software operations, `build` for a step and `buildPlan` for a `Task.Plan` |
| [Std.C](../Std/C.nk) | `gcc`, `ccAt`, `Optimization`, `StackProtection`, `codegenFlags`, `includeFlags`, `Dependency`, `dependencies`, `source`, `sourceFile`, `generated`, `compileLocal`, `compileStored`, `compileStoredPIC`, `localLinkCommand`, `linkStored`, `linkStoredObjects`, `linkShared`, `compiler`, `cxxCompiler`, `Language`, `Translation`, `Binary`, `Unit`, `compile`, `compilePIC`, `library`, `link`, `objects`, `schedule`, `commands` |
| [Std.Config](../Std/Config.nk) | `Feature`, `Requirement`, `Header`, `Function`, `SSE2`, `Neon`, `definitions`, `header`, `checks` |
| [Std.ELF](../Std/ELF.nk) | `Product`, `Executable`, `Library`, `Static`, `install`, `strip`, `shrink`, `wrapperRpath` |
| [Std.Library](../Std/Library.nk) | `Objects`, `Inputs`, `sources`, `Stored`, `compileStored`, `archiveStored`, `sharedStored`, `archiver`, `Archive`, `Dynamic`, `Dependent`, `Dual`, `Separate`, `useArchive`, `useShared`, `layout`, `schedule`, `commands` |
| [Std.Object](../Std/Object.nk) | `StoreRef`, `ProducerRef`, `select`, `asArtifact` |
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
| [Std.Producer](../Std/Producer.nk) | `Fields`, `field`, `Contract`, `contract`, `Producer`, `assume`, `derive`, `views` |
| [Std.Persist](../Std/Persist.nk) | `Persistent`, `persist`, `Plain`, `using`, `Job`, `workspace`, `direct` |
| [Std.Build](../Std/Build.nk) | `pure`, `bind`, `map`, `then`, `sequence`, `traverse`, `forEach`, `both`, `environment`, `withBindings`, `construct`, `constructOutputs`, `workspace`, `workspaceBytes`, `publish`, `select`, `provided`, `exportRef`, `Drv`, `derive`, `recipe`, `rename`, `appendArgs`, `withEnv`, `process`, `destination`, `bash`, `runCommand`, `fetchurl` |

`V.head` and `V.tail` require a vector of length `n + 1`, so `V.head V.Nil` fails at check time. `V.reindex` takes an equality proof, not a new length. See [tests/stdlib.nk](../tests/stdlib.nk) for a complete program and [the library tests](../crates/cli/tests/stdlib.rs) for rejected examples.

### Typed paths and processes

`Path root kind` tracks the location (`Store`, `Work`, `Output`, `Search`) and the intended use (`Directory`, `File`, `Executable`). `bin` turns a directory into an executable path under `bin/` without changing the root. A command keeps the root of its executable. `P.tool "cc"` is a `Search` executable resolved on the build environment’s `PATH`, not an absolute Nix builder. `Build.process` requires a store executable, while `TestVersion` in the catalog requires an installed output executable.

For instance, [tests/copy.nk](../tests/copy.nk) uses `cp` itself as the Nix builder. No Bash input is needed:

```haskell
!{ Object = "Std/Object.nk", B = "Std/Build.nk", P = "Std/Path.nk", C = "Std/Process.nk",
   coreutils : Object.ProducerRef = "coreutils" }

-- cp itself is the builder. Nix resolves the destination, not a shell.
main = {
  tools = P.store coreutils;
  source = P.bin tools "true";
  cmd = C.command (P.bin tools "cp") ["--", P.render source, B.destination P.outputFile];
  B.derive B.executable (B.process "x86_64-linux" "copy-true" cmd)
}
```

`B.destination` resolves an `Output` path using Nix's placeholder for `out`. Nix substitutes it in the argument vector before the builder starts. A literal `"$out"` would instead be passed unchanged. For stdout, use `Cmd.capture w cmd bindings` in a workspace. [The wrapper example](../examples/compat/Build.nk) explicitly requests Bash instead because `emit` handles only ordinary recipes.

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

You can also [select exports](../tests/import-patterns.nk) with a flat
record pattern instead of binding a namespace:

```haskell
!{
  { map = listMap, sum } = "Std/List.nk",
  { map = maybeMap, fromMaybe = _, ... } = "Std/Maybe.nk",
}

xs = listMap (n => n + 1) [1, 2, 3]
first = maybeMap (n => n * 2) (listToMaybe xs)
total = sum xs
main = { xs, first, total }
```

The first import binds only `listMap` and `sum`. The second binds `maybeMap`,
excludes `fromMaybe`, and opens the remaining public names, including
`listToMaybe`. The old name `map` is not bound by either import. To re-export
selected names, write a final record such as `{ listMap, sum }`.

| Import | Names introduced |
|---|---|
| `!{ L = "Std/List.nk" }` | A namespace, e.g. `L.map` |
| `!{ { map, sum } = "Std/List.nk" }` | Only `map` and `sum` |
| `!{ {...} = "Std/List.nk" }` | All public names, without a prefix |
| `!{ _ = "Std/List.nk" }` | None |

Every direct import still makes its exported dictionary implementations
available to search, regardless of name selection. Use `_` for an
instance-only import.

- Paths are literal `.nk` filenames. `"Totals.nk"` names a sibling;
  `"Algebra/Group/Basic.nk"` descends from the importing file's directory
  unless `Algebra` is a [package dependency](usage.md#share-source-packages)
  or a [configured library](usage.md#use-a-local-source-library).
  `"Std/List.nk"` always uses the bundled source. Each directory and filename
  stem starts with an ASCII letter or `_` and continues with ASCII letters,
  digits or `_`. Absolute paths, empty components, `.` and `..`, escapes and
  interpolation are not module paths. Imports are transitive and must be
  acyclic. The prelude is implicit.
- Each selected name must be exported, even when it is discarded with `= _`. Unqualified imports cannot conflict with each other or with local top-level declarations. Import patterns select names, not runtime values: they do not test constructors or unpack nested values.
- Start the final record at column one on its own line. Indent a record argument when continuing an application on a new line. Export fields do not bind names for one another. A file without an export record is private by default.
- Direct references preserve declaration identity, including types, constructors, generated eliminators and proofs. List each public name explicitly, as in [Std/Vec.nk](../Std/Vec.nk). Inline expressions are checked like ordinary definitions. The executable entry point is still a top-level `main`.

### Artifact imports

The entry file can bind immutable references from `naktam.lock` in the same
map as source modules. A typed binding in the entry is local to `main`; the quoted
name selects a lock entry. A [source key](usage.md#import-a-nix-package) such as
`"nix:nixpkgs#zlib^dev"` additionally declares how `naktam lock` acquires it.
A [named provider](usage.md#name-an-input-provider) such as `"input:tools#zlib^dev"`
keeps the provider's location in `naktam.toml` instead.
An unannotated import `headers = "input:tools^dev"` introduces an
[input namespace](usage.md#select-members-from-an-input-namespace) in
definition bodies and inline exports throughout the declaring file.
`headers.zlib` then refers to the same key. Static projections are resolved
before checking, respecting local binders; there is no runtime provider object.
It uses the same reference types and readers as any other binding.
For both typed imports and namespaces, the entry package can set a
[member prefix and default output](usage.md#set-provider-defaults). A written
`^OUTPUT` overrides the default, not an already selected artifact.

[Imported modules](usage.md#request-inputs-in-a-module) can request `input:`
keys from the entry package. In a module a typed request is a signed value,
private unless exported. Inline source keys and manual lock keys are entry-only.
The linker passes symbolic references to the definitions that need them.
The checker sees only the declared inputs, not unrelated pins. Requests for
the same key share one graph input even across modules. Source modules are
still linked and checked before construction.

```haskell
!{
  P = "Std/Path.nk",
  tool : Ref (P.Path P.Store P.Executable) = "compiler",
  page : Ref Text = "article",
}

main = {
  copy <- store (load page);
  pure { tool, original = page, default = copy }
}
```

`tool` and `original` forward their identities. `default` describes a new
persisted text file. The CLI selects `default` unless you pass `--output NAME`.
The record contains results, not actions: the linker does not insert `bind`
or `pure` around fields.

For a single output, return the computation directly. For example, replace
the `main` above with:

```haskell
main : Build (Ref Text)
main = store (load page)
```

`main = pure page` instead forwards the imported reference. In both cases the
CLI supplies the name `default` at publication. This does not change the
result type or turn plain `Build Text` into a persisted reference.

The lock supplies the source kind; the annotation supplies the interpretation.
[Std.Artifact](../Std/Artifact.nk) uses ordinary dictionary search for a
`Reader source a`. No file is inspected to infer its type.

| Annotation | Accepted source | Meaning of `load` |
| --- | --- | --- |
| `Ref Text` | Direct artifact or selected output | Read raw UTF-8 text |
| `Ref X.Bytes` with `X = "Std/Bytes.nk"` | Direct artifact or selected output | Read raw bytes |
| `Ref (P.Path P.Store kind)` with `P = "Std/Path.nk"` | Artifact, selection or producer | Return a path view; use `out` for a whole producer |

A path kind is a caller declaration, not a filesystem check. Forwarding a
whole producer preserves the producer; forwarding an explicit selection
keeps that selection, even for `out`. Import `O = "Std/Object.nk"` and use
`O.ProducerRef` for a whole producer or `O.StoreRef` for an artifact without
a more specific interpretation.

Write `Maybe` directly around an artifact reference type in the import map
when the key may be absent. The inner type may be an alias, as in
`seed : Maybe O.StoreRef = "seed"`. This is a choice about **presence**,
not an error handler. The checker requires a `Reader O.Store a` even when
there is no binding. A bare producer is invalid even for a path view that
would normally accept one. `Nothing` adds no input slot; `Just` uses the
same slot as other imports of that key. The program decides the fallback:

```haskell
!{ page : Maybe (Ref Text) = "article" }
main = (\{ Nothing => store (pure "No article"); Just file => pure file; }) page
```

For framed data, supply a signed reader before `main`. The decoder runs
only on `load`; a missing or ambiguous reader fails during checking.

```haskell
!{ A = "Std/Artifact.nk", O = "Std/Object.nk", C = "Std/Codec.nk", index : Ref (List Text) = "index" }
indexReader : A.Reader O.Store (List Text)
indexReader = A.Decode (C.decode (C.list C.text))
main = pure index
```

### Construction functions

`Std.Build` exports `Drv`, an ordinary record with `name`, `system`, `builder`
and `args`. Use `B.derive B.file spec` to obtain a `Build` of a typed file
reference. The [greeting](../examples/compat/main.nk) uses `B.Drv` for the recipe and
imports `bash` and `hello` as `Object.ProducerRef` identities. See [derivation records](../BUILD.md#derivation-records).

[examples/compat/Build.nk](../examples/compat/Build.nk) exports a reusable recipe. Its client [examples/compat/modular.nk](../examples/compat/modular.nk) uses the inferred record type:

```haskell
!{ Object = "Std/Object.nk", B = "Std/Build.nk", Recipe = "Build.nk", bash : Object.ProducerRef = "bash", hello : Object.ProducerRef = "hello" }

main = {
  recipe = Recipe.greeting bash hello;
  result <- B.derive B.file (override recipe { name = "modular-greeting" });
  pure { modular = result }
}
```

Write a construction as one `Build` computation. Put its external inputs in
the import map. The manifest supplies their identities; unrelated bindings
are not visible. Ordinary functions such as `Recipe.greeting` can still take
parameters. `main` itself cannot be a function, even when its type is
inferred from another definition. Use `pure` to forward an existing value.

On a record, `override` preserves existing fields and types. A literal replacement uses those field types to check lambdas, empty lists and indexed constructors. `overlay` takes every field from the right and keeps the other fields from the left. `merge` and `insert` require [fresh labels](../crates/verify/src/product.nk); they produce the canonical layout. Use `R.insert` when extending an abstract row whose layout is not yet known.

Forwarding a selected artifact preserves its output label, even when the
same producer is also forwarded as a whole:

```haskell
!{ Object = "Std/Object.nk", tool : Object.ProducerRef = "tool", headers : Object.StoreRef = "headers" }
main = pure { default = headers, compiler = tool }
```

For a `KnownMap a ks`, the patch is an ordinary GADT record, not a second
map. Every field must have type `a` and its label must be in `ks`. This
works for computed records too. For example, `override p { a = p.b, b = p.a }`
swaps the two inputs without changing `p` or allocating new producers.

When a key is a parameter rather than a literal, use [Std.KnownMap](../Std/KnownMap.nk).
`K.replace` requires evidence that the key exists; `K.lookup` takes any
key and returns a `Maybe`. For example, a helper can take a package map explicitly:

```haskell
!{ Object = "Std/Object.nk", K = "Std/KnownMap.nk" }

redirect : @{ks : List Text} -> (key : Text) -> ?{Member key ks}
        -> Object.ProducerRef -> Packages ks -> Packages ks
redirect = key => d => p => K.replace key d p
```

Replacing a missing key fails checking. `K.replace` is implemented in
Naktam as `override m (R.insert key value R.empty)` using `Std.Record`.

`B.allocate evidence` accepts a literal or computed record with `name`, `system`, `builder` and `args`, plus optional `env` (a record of text values, excluding reserved Nix attributes). Interpolating `${dep.out}` preserves the dependency in the builder, arguments or environment. Construction commands require a `Build` computation returning a `Ref a`, an `Objects` collection or a record of references or producer handles. See the [construction interface](../BUILD.md). For input-addressed builds, `outputs : List Text` declares one or more distinct output names (default `["out"]`). Each gets its own environment variable, which must not be shadowed in `env`.

`env` is an ordinary GADT record. You can extend it with `R.insert` or
pass a computed record directly, without sorting its fields. The checker
requires a known layout, `Text` values and permitted keys. A selected
output keeps its dependency even if it appears only in the environment:

```haskell
!{ B = "Std/Build.nk", Object = "Std/Object.nk", R = "Std/Record.nk", lib : Object.ProducerRef = "lib", tool : Object.ProducerRef = "tool" }

main = {
  headers = output lib "dev";
  vars = R.insert "INCLUDE" "${headers}/include" { FLAGS = "-O2" };
  pure { default = B.allocate evidence { name = "app", system = "x86_64-linux",
                    builder = tool.out, args = [], env = vars } }
}
```

For a fixed-output file, add `sha256 : Text` to the specification (not `env`). `graph`, `emit`, `add` and `build` require a context-free, canonical SHA-256 SRI string. Nix checks the actual file contents. `Build.fetchurl name url sha256` uses `builtin:fetchurl` without any locked inputs; it hashes the downloaded bytes, not an unpacked directory. For example, a standalone `main.nk` with no lock:

```haskell
!{ Build = "Std/Build.nk" }
main = pure { default = Build.fetchurl "hello-2.12.3.tar.gz"
  "https://ftp.gnu.org/gnu/hello/hello-2.12.3.tar.gz"
  "sha256-DV9gFUOC/uELEUocNOeF2LH0kgc64tOm97FHaHs2aqA=" }
```

Use `B.bash` with an imported shell to create a recipe. You can edit it
with `B.rename` or `B.appendArgs` before calling `B.derive`.

```haskell
!{ Object = "Std/Object.nk", B = "Std/Build.nk", bash : Object.ProducerRef = "bash" }
main = B.derive B.file (B.bash bash "x86_64-linux" "hello" "echo hello > $out")
```

### Publishing a wrapper

`emit` handles ordinary recipes, not native workspaces. The compatibility
examples use an explicit Bash input for redirection, whereas the [native
greeting](../examples/main.nk) uses `Cmd.capture`. From the repository root:

```sh
naktam emit examples/compat/main.nk > examples/compat/main.nix
naktam emit examples/compat/modular.nk > examples/compat/modular.nix
nix build ./examples#modular
```

For example, [examples/flake.nix](../examples/flake.nix) imports the generated functions like this:

```nix
let inputs = { inherit (pkgs) bash hello; };
in import ./compat/main.nix inputs // import ./compat/modular.nix inputs
```

Use the exact input names from the lock or passed to `emit`: package membership tests have already run. Paths are supplied later, so the wrapper does not hard-code the author's store paths. It preserves dependency references in builders, arguments and environment values. No compiler runs inside Nix evaluation, and no import-from-derivation is needed.

Commit the generated files alongside the flake. **Regenerate them after changing a source file, an imported module or the input names.** `nix build` uses the last generated version; `naktam build` always reads the sources. `cargo xtask test` checks the example wrappers for drift.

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

For [multi-repository development](usage.md#use-a-package-workspace-in-the-editor), set `initializationOptions.workspace` to the same TOML file used with `--workspace`. A watched-files notification reloads the package graph while keeping unsaved source buffers.

Complete bundled filenames after `"Std/` in the import map and exported members after an alias such as `L.`. Definitions in the standard library use virtual URIs such as `naktam-std:///Std/List.nk`. Clients can fetch the read-only source string with the `naktam/stdlibSource` request and parameters `{"textDocument":{"uri":"naktam-std:///Std/List.nk"}}`.
