# Pre-implementation review of negative occurrence summaries — 2027-01-01

Reviewed [the design](SPINE-SUPPORT.md), [TRUST](../crates/verify/TRUST.md),
[AUDIT](../crates/kernel/AUDIT.md), the [P10 review](SHARED-SPINES-REVIEW.md),
[sparse substitution](SPARSE-SUBSTITUTION-REVIEW.md), the surface guard,
`Spine`, `Term::{free,map_children,app,export}`, `captures`, `subst`,
`subst_owned`, `unaffected_by_subst`, and the copying control. Before Rust
edits `nix develop --offline .#formal -c make formal` passed, including
the audit of 1,965 declarations. [SpineSupport](../formal/Naktam/SpineSupport.lean)
proves absence for an arbitrary, possibly colliding tag, under lifted
substitutions, and derives unchanged argument storage's logical reading
from `Canonical.spine_fixed`. Only `propext` and `Quot.sound` arise in the
audit. The model does not prove the Rust summary, freshness or ownership.

* The model lifts tags through de Bruijn binders. In Rust take the union
  over **every** syntactic Local ID, without subtracting bound IDs. A
  missing bit excludes the target even under shadowing; a set bit proves
  nothing. Include domains, ranges, case bodies (not labels), annotations,
  lists and lambda bodies. This is not `free`, `closed` or a substitution
  environment. No assumption about the origin, size or uniqueness of IDs.
* Absence excludes capture renaming, but not spine reconstruction. Require
  nonempty arguments and a non-application head at every application visited.
  No union over a prefix may be published, including after budget failure.
  The current head is not part of its argument vector and must always be
  checked independently. A failure must fall through to ordinary substitution,
  even if a later call with warm children could complete within budget.
* P10 allowed no shared mutable syntax. Preserve that rule. The sole mutable
  metadata is an atomic word derived internally from immutable draft children.
  No shared read can change the tree. A relaxed load sees unknown or the
  complete word; it publishes no other data. Parallel stores for the same
  immutable vector must agree. Only the core storage module writes the word;
  expose no setter, generic computation callback or cache decoding. Clear
  before lending any mutable reference, including through nested indexing,
  iteration, `append` and `extend`. On copy-on-write preserve the old owner's
  word and start the detached storage unknown. No raw pointers or unsafe code.
* No dependence on compiler state is permissible. A proposal may share an
  immutable vector with a replay input, but it cannot assert a summary any
  more than it can override structural equality. Compare values, not metadata;
  preserve debug output, conversion, proof rejection, exported operand order,
  read logs, cost and fresh allocation even after an input has been warmed
  and then edited. Keep the copying control independent of the probe.

## Before separating head and argument substitution

`SpineSupport.reuse` was proved for an unrestricted head. In Rust substitute
on the head first as before, whether or not it contains the target. On a
borrowed tree, if it returns an application, append each unchanged argument
to its prefix without dropping arguments or flattening deeper than
`map_children` does. Otherwise clone the nonempty spine. On an owned tree,
keep the existing fallback for empty/nested applications and a local
becoming an application; the other heads cannot become applications.
Visit the head normally and skip only the vector traversal. No new fresh
allocation in the skipped children is possible, independently of the
head's fresh allocations. Test both turning a local into an application
and replacement with a plain head, and mutations of a shared child.
