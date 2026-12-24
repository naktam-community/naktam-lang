# M18: Infer the original goal for a bare result parameter

The failed [M17](MATHLIB-M17.md) proof is valid. It needs neither a new
indexed elimination rule nor a way to turn a proposition into data. The
problem was the implicit proposition supplied to `L.absurd`.

## Reproducer and diagnosis

The [regression](../crates/cli/tests/inference.rs) needs no imports, matches
or rational arithmetic:

```haskell
Void : Prop
Void = (p : Prop) -> p
absurd : @{p : Prop} -> Void -> p
absurd = h => h p
Goal : Nat -> Prop
Goal = n => 0 === 0 + n
law : (n : Nat) -> Void -> Goal n
law = n => h => absurd h
```

At `a773c63`, `absurd @{Goal n} h` checked, but the inferred call failed
replay with `expected 0 = 0 + n, found 0 = n`. The elaborator used the
simplified goal for `p`. Simplification may use a proved arithmetic law;
ordinary conversion does not identify `0 + n` with an unknown `n`. Also,
there is no visible addition in the arguments of `Goal n` for the ordinary
transport search to rewrite. The kernel was right to reject the submitted
term. In the original rational example, supplying the zero branch's exact
proposition explicitly also sufficed.

[Application inference](../crates/verify/src/infer.rs) now tries the
original goal with solved variables substituted when the *entire* result
is an unsolved parameter. The existing result guidance checks scope and
does not overwrite a solution. Simplified guidance remains available if
the original goal cannot solve the parameter. There is no new inference
under a computed result, no kernel change, and no additional equation or
replay attempt.

## What this proves

[The laws](../tests/m18/ApartLaws.nk) first quantify over M13's decision,
then specialize it to `decideNonzero` to obtain these statements about
M17's total functions:

- `Apart x zero` implies `Q.Same (Q.mul x (totalInverse x)) one`.
- `Apart y zero` implies `Q.Same (Q.mul (totalDivision x y) y) x`.

In the zero case the contradiction proves only the requested proposition.
In the other case the decision carries `Nonzero`; the proof reuses the
witness-indexed laws. No `Apart -> Nonzero` conversion is involved. M15's
raw-equality boundary still applies.

The [client](../tests/m18/Client.nk) proves both laws at concrete values.
It evaluates the reciprocal of `2/4` and the quotient of `2/4` by `-1/3`,
then checks that `(2 - 2)/3` maps to zero but does not satisfy the inverse
law. The [harness](../tests/m18.py) expects `[True, True, True, False]`
and checks both modules in default and reduced replay. The M17 negative
control rejects `Refl` at zero. The small inference regression also rejects
`Refl` for the open goal and `absurd h` as a natural number.

## Measurement

Three reduced checks per fixture with `target/debug/naktam`, including
imports, while the workspace suite was running. These are workload samples,
not a before/after performance comparison. None uses `fst`, `snd` or a
proof wrapper.

| Fixture | Explicit hidden applications | Median ms | Peak KiB |
| --- | ---: | ---: | ---: |
| Minimal, inferred | 0 | 208.4 | 18,356 |
| Minimal, explicit | 1 | 214.4 | 18,356 |
| ApartLaws | 0 | 6,456.9 | 56,440 |
| Client | 0 | 6,139.3 | 57,464 |
