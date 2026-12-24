# M7: topology and parameterized categories

**State the equality a theorem actually uses.** Continuity composes without
any extensionality premise. For a family of function spaces, associativity
holds by `Refl` on whole arrows, but the two identity laws compute only
after applying the arrow. Both distinctions are checked in ordinary Naktam.
No new record scope, universe, conversion rule or axiom is involved.

## Openness and preimages

[Topology.nk](../tests/m7/Topology.nk) bundles an openness predicate with
closure under the empty set, the whole space, binary intersection and
arbitrary union. Unlike the external `Topology.nk`, this fixture keeps
transport of openness along pointwise logical equivalence (`OpenExt`)
separate from the closure laws. `Topology` here means just that smaller
package. A client can supply the additional property when needed.

- `continuousComp` applies the two preimage proofs in sequence.
- For identity, the preimage is `x => u x`, not the variable `u`. The
  precise condition is `OpenEta`: if `u` is open then `x => u x` is open.
  `continuousId` and `idOpenEta` check both directions. `openEta` derives
  this condition from `OpenExt` without claiming equality of predicates.
- `continuousCong` transports continuity from `f` to `g` given
  `(x : X) -> f x === g x`. Rewriting in both directions gives pointwise
  equivalence of the preimages. Only the **source** needs `OpenExt`.

[TopologyClient.nk](../tests/m7/TopologyClient.nk) constructs the Sierpiński
space on `Bool`: `up u = u False -> u True`. The union proof keeps the
witness open and moves its membership proof from `False` to `True`.
The singleton containing `True` is open, but its preimage under negation
contains only `False`. `negationFails` uses this witness to **prove** that
negation is not continuous on this space. This is more than a rejected
attempt to build a proof. Double negation is continuous by `Bool.notNot`
and `continuousCong`. Changing the source to the discrete space makes even
single negation continuous.

## Indexed arrows

[Category.nk](../tests/m7/Category.nk) takes `obj : Type` and
`hom : obj -> obj -> Type` as parameters. `CatLaws` opens a `CatOps` record
with a matching lambda, as in [M4](MATHLIB-ALGEBRA.md). `Category` packages
that record and its laws with `Sigma`. The functor proofs use equality of
individual morphisms, never equality of functors. Composition lifts the
first preservation proof through the second map with `cong`, then uses
`trans` with the second preservation proof. [CategoryClient.nk](../tests/m7/CategoryClient.nk)
checks the terminal category, all three law projections, the identity
functor and its composition with itself.

[Functions.nk](../tests/m7/Functions.nk) exercises a genuinely indexed
family: for `X : I -> Type`, arrows from `i` to `j` are `X i -> X j`.
Both composites with identity reduce to `a => f a`. Applied to an argument,
they agree with `f` by `Refl`. Both ways to associate three arrows reduce
to the same lambda even before application.

For these operations the remaining condition for `CatLaws` is exactly:

```haskell
ArrowEta = I => X => (i : I) -> (j : I) -> (f : Hom I X i j) -> (a => f a) === f
```

`laws` consumes this premise for both identities; `etaFromLaws` recovers it
from left identity. This is a conditional construction, not a proof of eta
for arbitrary functions or an assumption of global function extensionality.

## Controls and measurements

[The harness](../tests/m7.py) checks all five modules and six negative
controls in default and explicit reduced replay. It rejects returning the
original openness proof for the identity preimage, reusing the discrete
source proof on the Sierpiński space, asserting whole-arrow identity by
`Refl`, using pointwise evidence as `ArrowEta`, reversing the two arrows
of a composite, and packaging operations with another record's laws.
Reduced diagnostic sizes in that order were 308, 515, 152, 1,176, 250 and
344 bytes. The controls check the reasons, not exact byte counts.

| Fixture | `fst` | `snd` | Median ms | Peak KiB |
|---|---:|---:|---:|---:|
| Topology | 2 | 1 | 263.1 | 20,132 |
| TopologyClient | 0 | 0 | 580.2 | 20,132 |
| Category | 2 | 3 | 1,259.4 | 42,028 |
| CategoryClient | 0 | 0 | 1,639.8 | 42,332 |
| Functions | 0 | 0 | 1,452.3 | 42,636 |

Five fresh `check --reduced` processes per fixture on Linux x86-64 with
the debug compiler at `2585f04`, including imports. RSS is the maximum
per fixture. Lexical counts exclude comments and imported source. No
fixture uses an explicit hidden application, `{ proof = ... }` wrapper or
`.proof` projection. Separately, all [baseline probes](MATHLIB-BASELINE.md)
behaved as expected and the unchanged external corpus passed 13/13 in
95.653 s with peak child RSS 291,484 KiB. The different module contents
and workloads make this a compatibility check, not a speed comparison.
`make verify` passed, including the integration and object tests, kernel
boundary, formal audit and 8,107 matching Rust/Lean cases.

## Follow-ups for M8

At `9953c95` both `make` functions annotated the local `Pair` with an
expanded `Sigma` as in M4. Two further substitutions in copies of these
fixtures failed in both replay modes:

- In `TopologyClient.laws`, replacing `univ = upUniv, empty = upEmpty`
  with `univ = h => h, empty = h => h` reports a type mismatch at the
  record. The named proofs have those same bodies with signatures.
- Replacing `Functions.etaFromLaws`'s body with `I => X => l => l.idLeft`
  reports `core check failed: open definition`. The checked version uses
  the generic `C.idLeft` accessor on `C.make ... l` instead.

[M8](MATHLIB-M8.md) fixed all three cases. The clients now use the direct
forms; the table above describes the original M7 fixtures.

```sh
nix develop .#formal -c cargo build --locked --workspace
nix develop .#formal -c python3 tests/m7.py --runs 5
nix develop .#formal -c python3 tests/mathlib.py --library ../naktam-mathlib
nix develop .#formal -c env RUST_TEST_THREADS=4 make verify
```
