# M4: group proofs without dependent records

**Choose the operations explicitly and infer only their laws.** For example,
`S.cancel xor` and `S.cancel xnor` work side by side on `Bool`. Neither call
passes a proof record explicitly. Leaving the operation implicit would ask the checker
to choose between two different groups. This is a library convention, not a
change to record scope, dictionary priority, conversion or the kernel.

## How to write a theorem

[Group.nk](../tests/algebra/Group.nk) separates `Ops a` from `Laws o`.
`Laws` is an ordinary function: its matching lambda opens the operation
record before constructing the law record. Thus `mul` in the type of
`assoc` is a local binding, never a sibling label. Computation can use
`Ops a` alone. A theorem can ask for a dictionary indexed by the chosen
operations:

```haskell
simplify : @{a : Type} -> (o : Ops a) -> ?{Laws o} -> (x : a) -> (y : a)
         -> o.mul (o.inv x) (o.mul x y) === y
simplify = o => ?{{...}} => x => y =>
  trans (sym (assoc (o.inv x) x y))
    (trans (cong (w => o.mul w y) (leftInv x)) (leftId y))
```

See [Scoped.nk](../tests/algebra/Scoped.nk) for how `cancel` reuses this
proof as `simplify o x y`. Use named dictionaries when two sets of laws
are in scope. [Hom.nk](../tests/algebra/Hom.nk) defines preservation of
multiplication, identity and composition without requiring group laws.
Only the proofs of preservation of the unit and inverse request laws for
both source and target. [Clients.nk](../tests/algebra/Clients.nk) uses
Boolean negation as a homomorphism from XOR to XNOR, where `False` maps
to `True`. Both [implementations](../tests/algebra/Boolean.nk) and their
laws are checked, not postulated.

Use `Sigma` when a caller actually needs one value. The client constructs
`Pair xor xorLaws` and can pass an arbitrary bundled `g` to the scoped
proof as `S.involutive (fst g) ?{snd g}`. The projections occur at this
boundary, not throughout the theorem library.

## Comparison

All five modules prove left simplification, left cancellation, uniqueness
of a right inverse and involutivity by the same argument. The last variant
weakens the assumptions: cancellation uses only associativity, left identity
and left inverse; the final two proofs also use right inverse. None of these
proofs needs right identity. The other four use a full group interface.

| Module | Lines | Chars | Helpers | `fst`/`snd` | Median ms | Peak KiB |
|---|---:|---:|---:|---:|---:|---:|
| [Bundled](../tests/algebra/Bundled.nk) | 27 | 1155 | 4 | 8 | 705.5 | 28868 |
| [Explicit](../tests/algebra/Explicit.nk) | 19 | 938 | 0 | 0 | 573.1 | 25924 |
| [Scoped](../tests/algebra/Scoped.nk) | 19 | 961 | 0 | 0 | 540.9 | 25924 |
| [Automatic](../tests/algebra/Automatic.nk) | 19 | 993 | 0 | 0 | 567.1 | 25540 |
| [Properties](../tests/algebra/Properties.nk) | 35 | 2141 | 4 | 0 | 429.4 | 20116 |

With both groups visible, the client proves the same statement five ways:

```haskell
bundled = B.involutive packed
explicit = E.involutive xor xorLaws
scoped = S.involutive xor
automatic = A.involutive @{Bool} ?{xor}
properties = P.involutive xor xorLaws.assoc xorLaws.leftId xorLaws.leftInv xorLaws.rightInv
```

Only the automatic call needs explicit hidden applications here (two).
The fully explicit version is slightly shorter at the definition site and
is useful when several proofs compete. The property version exposes the
weakest premises of this proof, at the price of repeating them. Its four
helpers are reusable predicates, whereas the bundled helpers are a type
alias and three operation accessors. This small comparison does not show
that one encoding is universally faster or that all dependent data can be
replaced by dictionaries.

## Controls and the original alias limitation

[The harness](../tests/algebra.py) checks the clients in both default and
reduced modes. It also requires that:

- `A.involutive True` with both groups visible reports ambiguity and names
  both candidates. A module-local `chosen : Ops Bool` resolves it.
- Passing `xnorLaws` explicitly as evidence for XOR is a type mismatch.
- A generic `Laws p` cannot discharge `Laws o` for an unrelated parameter.
  The diagnostic must identify the mismatched dictionary argument.

There was a small, separate elaboration failure. The baseline R04 probe
converts an **already constructed** pair through an alias. In contrast,
checking the constructor directly against the alias failed even locally:

```haskell
Both : Type -> Type
Both = a => Sigma a (x => a)
example : Both Bool
example = Pair True False
```

On `f36ba95`, `check --reduced` reports `expected a dependent pair`.
Changing only the annotation to `Sigma Bool (x => Bool)` succeeded.
[M8](MATHLIB-M8.md) fixed constructor selection without changing conversion.
The client now uses `packed : B.Group Bool` directly. Supplying XNOR laws
to `Pair xor` is still rejected.

## Reproduce

```sh
nix develop .#formal -c cargo build --locked --workspace
nix develop .#formal -c python3 tests/algebra.py --runs 5
nix develop .#formal -c python3 tests/mathlib.py --library ../naktam-mathlib
```

`make test` runs the client checks without timing thresholds. The table
uses the Linux x86-64 debug compiler at `f36ba95`, five fresh
`check --reduced` processes per module in rotating order, including import checking.
Times are median wall times and memory is the largest per-process peak RSS.
Counts cover each proof module including imports and exports, excluding
comments, blank lines, trailing whitespace and newlines. The shared group
definition and the clients are not counted. All 13 original Mathlib modules
and the M0–M3 probes passed separately; these fixtures do not replace them.

A second five-run comparison gave medians of 709.8, 571.9, 543.9, 567.2
and 430.9 ms in table order. `make verify` passed on the research branch
(444 workspace tests and 8,107 Rust/Lean cases); the integration suite
also passed again with the new client checks enabled.
