# M11: Setoid algebra

The [M10 integers and rationals](MATHLIB-M10.md) both satisfy the laws of
commutative rings with identity under their respective `Same` relations.
The [clients](../tests/m11/Clients.nk) apply the same four theorems to
both: additive cancellation, double negation, right distributivity and
multiplication by zero. These are proofs for arbitrary inputs, not tests
of selected numerals. There is no rational reciprocal or field claim here.

## Reuse laws, not representations

[The law predicates](../tests/m11/Laws.nk) follow the [M5 approach](MATHLIB-LAWS.md)
of indexing each property by its operations. M11 adds the relation as an
explicit index. For example, `Associative r op` concludes
`r (op (op x y) z) (op x (op y z))`, not an equality of representatives.
Three ordinary record types combine the properties:

| Package | Required evidence |
|---|---|
| `CommMonoid` | Respect in both arguments, associativity, commutativity, right identity |
| `Abelian` | Additive commutative monoid, respectful negation, right inverse |
| `CommRing` | Additive abelian group, multiplicative commutative monoid, left distributivity |

These are laws relative to `r`; the fact that `r` is an equivalence comes
separately from the [M6 setoid](MATHLIB-SETOIDS.md). Commutativity and
transitivity give left identity and left inverse. [The other generic
proofs](../tests/m11/Consequences.nk) replace equality reasoning in the
[M4 group proofs](MATHLIB-ALGEBRA.md) with symmetry, transitivity and
respectfulness. To cancel `x` in `y + x ~ z + x`, add `−x` on the right of
both sides. Binary respectfulness needs the given relation on sums **and**
reflexivity on `−x`. Reassociate and apply the inverse and identity laws.
This also proves uniqueness of an additive inverse and double negation.

Right distributivity uses just multiplication commutativity, left
distributivity and addition respectfulness. Multiplication by zero is a
client of the complete ring package, not an extra premise. With `t = x*0`,
prove `t + t ~ x*(0 + 0) ~ t ~ 0 + t` and cancel the common right summand.

## Which equalities transfer?

[Integer addition](../tests/m11/Addition.nk) and [multiplication](../tests/m11/IntegerRing.nk)
are associative and commutative even on representatives. For product
associativity, regroup four natural products for one component and swap
the last factor's positive and negative parts to get the other. Ordinary
`===` suffices here and for distributivity. `related` turns these proofs
into `Same` proofs. The converse would be false: `1 + (−1)` gives
`Diff 1 1`, not `Diff 0 0`. The additive group uses M10's inverse theorem.

[Fraction comparisons](../tests/m11/Fractions.nk) need no equality between
denominator witnesses. For [addition](../tests/m11/RationalSum.nk), both
parenthesizations of `x/a + y/b + z/c` collect the integer terms `bc*x`,
`ac*y` and `ab*z`. [Multiplication](../tests/m11/RationalMul.nk) can reuse
integer associativity on the numerators and natural associativity on the
denominators directly.

[Distributivity](../tests/m11/RationalRing.nk) needs more than matching
components. Expanding `(x/a)*(y/b + z/c)` changes the denominator from
`a*(b*c)` to `(a*b)*(a*c)`. The latter contains an extra factor `a`.
Integer distributivity and the M10 scaling lemmas give exactly the same
factor on the numerator. `scaled` proves cross-product equivalence, without
reducing either fraction. With all three inputs equal to `1/2`, the two
denominators are **8 and 16**.

## Replay limits worth preserving as reproducers

[M12](MATHLIB-M12.md) fixed all six cases. The fixtures now use the forms
that failed here; the observations and measurements below refer to M11.

At `35286d0` plus these fixtures, the following substitutions in separate
temporary copies failed in **both** default and explicit reduced mode:

- Replace the body of `RationalSum.sum` with
  `{ respect = C.addRespect, assoc, comm, unit }`, or `RationalMul.product`
  with `{ respect = C.mulRespect, assoc, comm, unit }`. Core checking fails
  at the concrete record. `L.monoid` checks the same record generically
  and then accepts the concrete laws.
- In `RationalRing.distribute`, replace the first two explicit arguments
  of `F.scaled` with `(Q.num (Q.mul x (Q.add y z)))` and
  `(Q.den (Q.mul x (Q.add y z)))`. This reports a reduction limit. Writing
  out the numerator and denominator in terms of the input components
  instead avoids unfolding a nested fraction during comparison.
- In `Clients.rationalCancel`, substitute `(S.relation Q.rationals)` for
  `Q.Same`. In `Clients.integerZero`, substitute `(S.relation Z.integers)`
  for `Z.Same`. In `Clients.integerCancel`, substitute `I.ring.group` for
  `B.group`. Each gives a core check failure with a large expanded record.
  Supplying the named relation and the group's own binding works. The
  complete ring still passes directly to `mulZero`, where the projections
  are checked with abstract operations.

Only the `F.scaled` experiment explicitly reports a reduction limit. These are
not mathematical counterexamples, and the suite does not require these
alternative spellings to keep failing. The accepted forms use the ordinary
checker without changing its limits, the core or the language.

## Controls and measurements

[The harness](../tests/m11.py) checks all nine modules and six invalid
clients in both modes. It rejects changing the additive unit, supplying
addition's group for multiplication, changing the relation to raw equality,
reusing addition congruence for multiplication, asserting representative
equality for the additive inverse law, and equating the raw denominators
in the distributivity example. Reduced diagnostics in
that order measured 508, 599, 462, 739, 165 and 123 bytes. Tests assert
reasons, not sizes.

A separate client imported `Algebra/Clients.nk` with `--library Algebra=tests/m11`.
It applied `rationalCancel` to recover `1/2 ~ (4 − 2)/4` after adding `−1/3`
to each, and checked both distributivity directions. The `1/2` example
evaluated to `True` for `Same` and `False` for denominator equality.

| Module | Median ms | Peak KiB |
|---|---:|---:|
| Laws | 347.4 | 19,840 |
| Consequences | 486.2 | 28,844 |
| Addition | 643.0 | 23,864 |
| IntegerRing | 817.8 | 24,716 |
| Fractions | 812.7 | 25,320 |
| RationalSum | 1,596.7 | 27,320 |
| RationalMul | 1,615.7 | 27,912 |
| RationalRing | 2,714.4 | 29,668 |
| Clients | 3,487.1 | 38,632 |

Five fresh debug `check --reduced` runs per module on Linux x86-64,
including imports and overlapping other tests. Peak RSS is the maximum
per module. Excluding imported source and comments, all nine modules have
zero explicit hidden applications, `fst` or `snd` projections, proof
wrappers or `.proof` projections. The baseline probes behaved as expected;
the 13 unchanged external Mathlib modules passed in 98.810 s of module
checks, peak child RSS 291,692 KiB. `make verify` passed the workspace,
integration, object and kernel-boundary tests, the Lean audit of 1,603
theorems and definitions, 8,107 matching Rust/Lean cases and formatting.

```sh
nix develop .#formal -c cargo build --locked --workspace
target/debug/naktam check --reduced --library Setoids=tests/setoids \
  --library Numbers=tests/m10 tests/m11/Clients.nk
nix develop .#formal -c python3 tests/m11.py --runs 5
nix develop .#formal -c python3 tests/mathlib.py --library ../naktam-mathlib
nix develop .#formal -c env RUST_TEST_THREADS=4 make verify
```
