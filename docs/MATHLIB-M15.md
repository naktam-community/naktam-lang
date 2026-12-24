# M15: The raw equality boundary

The unchanged external Mathlib corpus passes all 13 modules on the current
research compiler. Inspecting its constructive `FieldTheory` API exposed an
important representation boundary for the new rationals.

## Evidence

The rational type stores a numerator and positive denominator. Consequently,
`1/2` and `2/4` are different raw constructor values even though the
cross-multiplication relation `Q.Same` proves them equivalent. The checked
client demonstrates both facts:

- `Q.Same half twoFourths` is accepted by `Refl`;
- `half === twoFourths` is rejected because the constructor values differ;
- the executable `Q.decide` returns `True` for the setoid relation.

The [boundary harness](../tests/m15.py) checks the positive client in default
and reduced replay, evaluates it, and checks the raw-equality rejection.

## Design consequence

The external `FieldTheory` laws are stated with ordinary equality and a total
inverse. The M13/M14 rational field instead states laws over `Q.Same` and
requires indexed positive nonzero data for inverse construction. These
interfaces cannot be connected by renaming the relation: doing so would
claim raw equality between different representations. A direct adapter would
need canonical representatives, quotient semantics, or stronger equality
principles. M15 therefore keeps the constructive setoid interface explicit
and records this boundary without adding any of those language features.

This follows the corpus result with a concrete design conclusion: preserve
M10–M14's setoid-based rational field as the useful API for noncanonical
representatives. No compiler, kernel, external corpus, or trusted interface
was changed.
