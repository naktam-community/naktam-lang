# M8: pair aliases and record elaboration

The [M4 constructor failure](MATHLIB-ALGEBRA.md#controls-and-the-original-alias-limitation)
and [two M7 failures](MATHLIB-M7.md#follow-ups-for-m8) were independent.
All three reproduce on `9953c95` with both `check` and `check --reduced`.
The fixes change the terms proposed by the elaborator, not the rules that
accept them. There is no new record scope, function eta or proof irrelevance.

## 1. Select the pair operation through an alias

```haskell
Both : Type -> Type
Both = a => Sigma a (x => a)
example : Both Bool
example = Pair True False
```

The R04 baseline converted a **value** with an alias type. This example
instead needs the alias to select a **constructor**. Inference preserves a
unary type constructor such as `Both` for higher-order arguments. The old
overload selector looked for a sort-specific `Sigma` on that preserved
head and failed before inspecting either argument.

[Application checking](../crates/verify/src/infer.rs) now peels transparent
aliases for `Pair` and `certify` selection only. The existing checked
signature still determines both components, and the application must
still match the original goal. An absent goal, a non-pair alias and
`certify` with a data-valued second field are errors. `Pair 1 Refl` for a
family requiring `1 === 0` now fails at the evidence rather than at `Pair`.

[The algebra client](../tests/algebra/Clients.nk) uses the imported
`B.Group Bool` directly. Pairing XOR with XNOR laws still fails.
[Setoids](../tests/setoids/Setoid.nk), [maps](../tests/setoids/Map.nk),
[topologies](../tests/m7/Topology.nk) and [categories](../tests/m7/Category.nk)
no longer repeat an expanded `Sigma` in a local binding.

## 2. Recognize a field's own predicate binders

```haskell
Void : Prop
Void = (p : Prop) -> p
R : Type
R = { f : Void -> Void }
r : R
r = { f = h => h }
```

`Void` is a named proposition. In the inferred type of the inline lambda,
its result can instead appear as `(p : Prop) -> p`. After checking the
field, `p` is no longer in the enclosing local environment. Looking only
there classified the inferred field as a data cell instead of a proof cell.
The source-level mismatch displayed nearly identical types because the
record printer hides this layout distinction.

[Record elaboration](../crates/verify/src/records.rs) now looks up the
result head by binder identity in the field's own function type as well
as in the surrounding scope. The predicate must return `Prop` at exactly
the supplied arity. This covers both `p : Prop` and `p : Nat -> Prop`
applied to a natural. [The topology client](../tests/m7/TopologyClient.nk)
can now write `empty = h => h` inline. No sibling field becomes a binder.

## 3. Keep embedded layouts well scoped

```haskell
wrap : (Bool -> Bool) -> Bool -> Bool
wrap = f => x => f x
R : (Bool -> Bool) -> Type
R = f => { law : wrap (wrap f) === wrap f, other : Bool }
get : (f : Bool -> Bool) -> R f -> Bool
get = f => r => r.other
```

Even reading `other` embeds the layout of `law` in the projection's
arguments. Reduction can leave one copy of `wrap`'s lambda inside another
with the same binder ID. The term has no escaping source variable, but
replay correctly rejects a repeated nonzero binder on one path as an open
definition. Nested product types such as `Delay (Delay Bool)` with
`Delay = a => Nat -> a` exhibit the same issue without any proof fields.

Before embedding a layout, the elaborator renames only shadowing binders
with fresh IDs and capture-avoiding substitution. A product binder scopes
its range, not its domain. Sibling occurrences need no renaming. The
[function-space client](../tests/m7/Functions.nk) now returns `l.idLeft`
directly. The stronger claim `wrap (wrap f) === f` still fails by `Refl`.

## Verification and measurement

[Inference regressions](../crates/cli/tests/inference.rs) exercise the
positive terms through evaluation, reject invalid evidence and data, and
cover projection and override. The algebra, setoid and M7 harnesses check
the simplified clients in both replay modes. The original ten local and
imported positive probes went from rejection to acceptance in both modes:
two pair constructors, two proof-field cases, four nested-layout cases
and the two original M7 substitutions.

Five alternating runs per configuration, fresh Linux x86-64 debug compiler
processes with `check --reduced`, including imports. The first two columns
use the **same** fixtures from `9953c95`; the third checks the simplified
clients. Times are median wall milliseconds. RSS is the maximum for the
simplified client in KiB.

| Module | M7 | M8 on M7 source | M8 simplified | Peak KiB |
|---|---:|---:|---:|---:|
| Topology | 289.5 | 292.0 | 288.2 | 18,244 |
| TopologyClient | 598.8 | 602.0 | 550.1 | 18,884 |
| Category | 1,260.6 | 1,262.2 | 1,253.4 | 41,884 |
| CategoryClient | 1,607.6 | 1,644.8 | 1,547.1 | 42,180 |
| Functions | 1,490.5 | 1,436.2 | 1,504.8 | 42,484 |

The M7 source counts are unchanged: no explicit hidden applications or
proof wrappers, four `fst` and four `snd` tokens across the fixtures. All
six M7 negative controls retained their rejection reasons and stderr sizes.

The baseline probes retained their expected outcomes. Both compilers
checked all 13 unchanged external modules, with other tests running:
98.981 s / 291,480 KiB on M7 and 107.035 s / 291,652 KiB on M8. To check
single-run increases above 10%, we alternated the two compilers on the
same external files. Median seconds (M7 → M8) over three runs each:
`Apartness` 0.439 → 0.454, `LatticeTheory` 1.784 → 1.792, `SetTheory`
0.406 → 0.407, `CategoryTheory` 3.307 → 3.194.
For `Examples` two runs each in opposite orders gave 36.030 → 36.369 s.
None of these repeated comparisons showed a slowdown above 10%.

`make verify` passed on the combined changes through `637c30b`, including
integration, object interchange, kernel-boundary checks, the Lean audit
and 8,107 matching Rust/Lean cases. No trusted code or external Mathlib
sources changed.

```sh
nix develop .#formal -c cargo build --locked --workspace
nix develop .#formal -c cargo test --locked -p naktam-cli --test inference
nix develop .#formal -c python3 tests/m7.py --runs 5
nix develop .#formal -c python3 tests/mathlib.py --library ../naktam-mathlib
nix develop .#formal -c env RUST_TEST_THREADS=4 make verify
```
