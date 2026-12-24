# M10: Constructive integers and rationals

Can the [M6 setoids](MATHLIB-SETOIDS.md) support arithmetic when several
representations denote the same number? Yes. The [client](../tests/m10/Client.nk)
uses `(3 − 1)/4` and `−2/6`, changes both operands to `1/2` and `−1/3`,
and proves that the original sum represents `1/6` and the product `−1/6`.
It uses the binary congruence proofs and transitivity from the packaged
rational setoid, not just evaluation of the final answers.

The six modules are ordinary Naktam. They import the existing setoid
modules through [M9's library mapping](MATHLIB-M9.md). No normalization,
primitive quotient, proof irrelevance or new checker rule is needed. This
is not a proof of all the ring or field laws, nor a division algorithm.
[M11](MATHLIB-M11.md) builds commutative ring proofs on these operations.

## What is equal?

- [Integer](../tests/m10/Integer.nk) represents a difference `p − n` as
  `Diff p n`. `Same (Diff p n) (Diff q m)` means `p + m === n + q`.
  Adding a common offset preserves the value. Negation swaps the parts;
  multiplication collects the two positive and two negative products.
  The proof that `x + (−x)` represents zero does not require either part
  of the sum to be zero.
- [Rational](../tests/m10/Rational.nk) represents `x/a` by `Frac x a ha`,
  where `ha` proves that `a` is positive. Two fractions `x/a` and `y/b`
  are related if `b*x` and `a*y` are related **as integers**. Multiplying
  both parts by a positive natural preserves this relation. The map
  `whole` to denominator one preserves and reflects integer equivalence.
- Each `decide x y` returns `Dec (Same x y)` using the natural equality
  decision from `Std/Decidable.nk`. This provides evidence for the relation
  or a refutation, not `Dec (x === y)`. Representatives are inspectable;
  the raw denominator, for example, need not agree on related fractions.

## Where the proofs matter

[Natural](../tests/m10/Natural.nk) cancels a shared right summand by
induction. For multiplication, a positive factor lets us strip one whole
block from each side; a successor cannot equal zero. `Positive` reduces to
`Void` at zero and a reflexive equality at successors. The proof that a
product is positive supplies the denominator witness for both operations.

For transitivity, suppose `b*x ~ a*y` and `c*y ~ b*z`. Scale the first
proof by `c` and the second by `a`. Commuting the factors aligns the middle
terms, giving `b*(c*x) ~ b*(a*z)`. Cancel `b` using the middle fraction's
positivity proof. Without that condition, `0/0` would relate every pair
of fractions through itself.

[Scale](../tests/m10/Scale.nk) proves equalities of actual integer
representatives, so these rearrangements can use ordinary equality
rewriting. [Congruence](../tests/m10/Congruence.nk) separates that rewriting
from the two input equivalences. For `x/a ~ u/b` and `y/c ~ v/d`, the
product proof groups `b*x` with `d*y` and `a*u` with `c*v`. The sum proof
first distributes the opposite denominator over each numerator. It then
scales the first input equivalence by `c` and `d`, and the second by `a`
and `b`, before applying integer addition congruence. Neither proof has to
compare the witnesses stored in `Frac`.

## Replay and measurements

[The harness](../tests/m10.py) checks every module in default and explicit
reduced mode. It rejects cancellation by zero, a zero denominator, `−1 ~ 0`,
`1/2 ~ 1/3`, a shift proof used as representative equality, and a fraction
equivalence proof used as denominator equality. Reduced diagnostics measured
167, 179, 125, 126, 353 and 1,357 bytes respectively. The tests check the
reason, not the size. Evaluation also checks the seven decision tags
`[True, False, True, False, True, True, False]`.

In a separate spot check, all 200 decisions agreed with Python's
`fractions.Fraction`. For each ordered pair from `−1/2, 0, 2/3, −3, 3/4`,
the check compared the first input, its negation, the sum and the product
against both the expected value and that value plus one. The inputs and
targets used independently rescaled fractions and offset integer parts.

| Module | Median ms | Peak KiB |
|---|---:|---:|
| Natural | 303.0 | 20,712 |
| Integer | 464.9 | 22,376 |
| Scale | 490.2 | 22,888 |
| Rational | 634.1 | 23,912 |
| Congruence | 971.0 | 25,448 |
| Client | 1,041.9 | 26,088 |

Five fresh debug `check --reduced` processes per module on Linux x86-64
with the compiler at `bef239b`, including imports. Peak RSS is the maximum
per module. Excluding comments and imports there are no `fst`/`snd`
projections, proof wrappers or `.proof` projections. The only four explicit
hidden arguments supply the carriers and setoids to `Map.respectful` in
the client.

### Representation cost

In a temporary copy, replace the `Int` declaration and the two accessors
in `Integer.nk` with the following, keeping the remainder of the proofs
and the imports unchanged:

```haskell
Int : Type
Int = { pos : Nat, neg : Nat }
Diff : Nat -> Nat -> Int
Diff = p => n => { pos = p, neg = n }
pos : Int -> Nat
pos = x => x.pos
neg : Int -> Nat
neg = x => x.neg
```

Five alternating reduced checks per representation, during other tests,
gave these medians. The two versions only differ in this block.

| Module | Constructor ms | Record ms |
|---|---:|---:|
| Integer | 499.5 | 1,432.5 |
| Scale | 581.5 | 1,942.3 |

With the record, both modes reached `Rational.laws` but failed to package
the equivalence. The diagnostic at `S.make` reported a reduction limit,
even though the expected and found types both printed as
`Std.Relation.Equivalence Rat Same`. The two-argument constructor avoids
this failure without raising the limit. This comparison concerns the
nested projections in these fixtures, not all uses of records.
With [M12](MATHLIB-M12.md), the record version also checks and runs the
arithmetic client in a temporary copy.

### Compatibility and reproduction

The baseline probes behaved as expected. The 13 unchanged external
Mathlib modules passed in 98.120 s total, peak child RSS 291,588 KiB.
`make verify` passed, including integration and object checks, the kernel
boundary, the Lean audit of 1,603 theorems and definitions, and 8,107
matching Rust/Lean cases.

```sh
nix develop .#formal -c cargo build --locked --workspace
target/debug/naktam eval --library Setoids=tests/setoids tests/m10/Client.nk
nix develop .#formal -c python3 tests/m10.py --runs 5
nix develop .#formal -c python3 tests/mathlib.py --library ../naktam-mathlib
nix develop .#formal -c env RUST_TEST_THREADS=4 make verify
```
