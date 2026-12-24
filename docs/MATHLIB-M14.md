# M14: Division laws over rational setoids

M14 strengthens M13's constructive rational operations with a generic
cancellation theorem and clients that exercise different representatives of
the same rational. It adds no language syntax, compiler behavior, trusted
replay rule, primitive, axiom, or external dependency.

## Generic cancellation law

`Field.divisionRight` takes a field package and explicit nonzero evidence for
`y`. It proves

```text
(x / y) * y ~ x
```

by associativity, commutativity, the inverse law, and the multiplicative unit
law. The result is stated using the field's relation, so it works for setoids
without requiring quotient representatives or equality of raw values.

## Rational client

The client defines the same rational as both `1/2` and `2/4`, with separate
indexed `Nonzero` witnesses. It checks that:

- `(3 / (1/2)) * (1/2) ~ 3` by the generic field theorem;
- `3 / (1/2) ~ 6`;
- `3 / (1/2) ~ 3 / (2/4)` in both decision directions.

Evaluation returns `[True, True, True, True]`. The negative control supplies
nonzero evidence indexed by `1/2` where evidence for `2/4` is required. Both
ordinary and reduced replay reject the mismatched index. This preserves the
constructive boundary: equivalent values can be related by the setoid proof,
but dependent computational evidence is not silently moved between them.

## Verification and measurement

The [M14 harness](../tests/m14.py) is part of `tests/integration.sh`. It checks
the client in default and reduced replay, validates evaluation output, and
checks the invalid evidence control. Three fresh debug `check --reduced` runs
of the client, including imported dependencies, had a median of 4,727.5 ms
and peak child RSS of 52,820 KiB on Linux x86-64. This is a baseline for the
proof-heavy client, not a speedup claim.
