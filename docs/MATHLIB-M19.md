# M19: Multiplicative apartness laws

M19 adds the multiplicative apartness laws needed by the external constructive
field interface, while keeping rational equality as the checked relation. The
new `Multiplicative.nk` module is generic over a setoid and derives laws for
`Apart r x y = Not (r x y)` from a commutative multiplication package,
zero multiplication, one-apart-zero, and the conditional inverse law.

## Derived laws

For rationals, the instance in `tests/m19/Rational.nk` provides:

- one is apart from zero;
- a product of two apart-from-zero values is apart from zero;
- a product apart from zero reflects apartness to either factor;
- the reciprocal of an apart-from-zero value is apart from zero;
- the reciprocal taken twice is setoid-equal to the original value.

The product laws use cancellation by the inverse from M13. If `x*y` were
setoid-equal to zero, it would also be setoid-equal to `x*0`; cancellation
would make `y` equal to zero. The reciprocal law uses the M18 inverse law and
one-apart-zero. Double reciprocal uses the existing inverse uniqueness lemma;
it does not require raw equality or function extensionality.

## Representation boundary

The client uses a noncanonical fraction `(3 - 1)/4` and proves its laws
through `Q.Same`. A negative control rejects raw reflexivity for the double
reciprocal, and another rejects product apartness when one factor is zero.
The client evaluates to:

```text
[True, True, False, False, True, True]
```

The first two entries confirm one and a nonzero product are apart. The next
two confirm that multiplying by a noncanonical zero is not apart. The final
entries confirm reciprocal apartness and the double-reciprocal setoid law.

The harness checks the generic package, rational instance, client, and both
negative controls in default and reduced replay. No compiler, kernel,
primitive, axiom, or trusted interface changed.
