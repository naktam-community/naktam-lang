# Separating derivation descriptions and identities

See [derivation records](../BUILD.md#derivation-records) for a working example.

## Implemented boundary

You can write an ordinary record, pass it through functions, change its
arguments, and *then* create one producer. Conversely, given an
imported `.drv` there may be no recipe available to the checker. Treating an
editable record as the identity of a producer would either require reading
that file or allow unrelated outputs to be spliced into a producer.

* `Std.Build.Drv` is the four-field recipe record.
  Environment, fixed-output and output-list extensions use
  the existing checked record adapters. The record has no identity field.
* `B.derive view description` creates one producer and returns a `Build (Ref a)`.
  For named outputs `Std.Producer.derive layout description` uses the contract's
  output names and creates one opaque producer. `Std.Producer.views` projects
  every field from that producer; a projected row cannot substitute for it. Neither
  operation registers or realizes anything. An immutable `Ref` is the result,
  not a way to recover or edit the original recipe.
* The runtime still needs opaque leaves: a direct artifact cannot be used as
  a producer, and naming a path cannot grant either capability. The two former
  host carriers now share one private family `Handle : Kind -> Type` indexed
  by a checked enumeration `Artifact | Producer`. Only the host family is assumed.
  A bare `Handle` is not an object type. There is no cast or eliminator for it.
  Import `Object.ProducerRef` for a producer or `Object.StoreRef` for an
  artifact. The latter is `Ref Object.Store`; `refStore` exposes the handle
  at a raw reader boundary. An artifact pin cannot be imported as a raw handle.
* Keep host operation arities, symbolic slot order, typed constructor layouts,
  manifest versions and the native wire format. The index is part of a type,
  not a new operand. Exact slot checking must still distinguish two inputs of
  the same kind. The opaque family is not a data codec or a new trust rule.

## Dependencies follow the final recipe

An interpolated artifact carries its identity through the builder, arguments
and environment. A literal string spelling the same path does not. Editing
away the only use of `dev` removes that dependency from the new recipe
without changing the original. Repeating a selection keeps every argument
but only requires that output once. Forwarding a producer and its selected
`out` preserves two different export kinds without adding a consumer.

The [dependency fixture](../tests/build/recipe-dependencies.nk) exercises
these cases. Run `cargo xtask derivation-baseline` after building the
debug CLI to check graph counts and measure checking time offline. The
[continuation tests](../crates/cli/tests/build.rs) cover deferred recipes;
[store interchange](../crates/xtask/src/integration/objects.rs) checks actual registration.

## Review before changing the frozen inventory

The [trust inventory](../crates/verify/TRUST.md) and [rule audit](../crates/kernel/AUDIT.md)
require closed host types, erasure masks derived from their telescopes, and
replay of the exact mixed input product. Recipe policy and the two index
constructors can be checked. The identity family cannot be implemented as a
public record of strings: it has to carry an external identity without any
constructor from ordinary program data. No additional computation, conversion,
proof or host operation is needed. Recheck the index declaration before
assuming the family; check the compatibility definitions before using them.

The [Lean comparison](../formal/Naktam/Identity.lean) models arbitrary direct
identities, producers and labels. It compares the old disjoint union against
the two indexed fibers in both directions. Selection recovers exactly the
producer and label, and a selected artifact is not a whole producer even for
`out`. This is a model of the interface, not a proof of the Rust decoder,
compiler, execution backend or integrity of concrete paths. Replay mutations
must separately reject altered kinds and forged values. Inspect the frozen
signatures, test static and deferred paths and run the formal gate.
