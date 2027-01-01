# What a `Verified` program guarantees

`verify` first elaborates the source, then [replays](../kernel/src/lib.rs) the resulting
[terms](../core/src/term.rs) in declaration order. Replay, not elaboration,
produces the definitions and runtime layouts used by the evaluator. This is a
second typing judgment, **not a machine-checked proof of kernel soundness** or
of equivalence between normalization, evaluation and the backends.

The separate [Lean development](../../formal/README.md) proves soundness of a
reference checker for a logical fragment, not of this Rust implementation.
A [test-only exporter](src/kernel/crosscheck.rs) compares concrete judgments
with that model. Replay's closedness traversal also provides the canonical
binder-indexed view for this comparison. Products extend the scope only in
their ranges, even anonymous binders shift outer slots, and a local can never
refer to ID zero. The Lean decoder checks the same opcode order by re-encoding
every fixture. The correspondence does not cover unmodeled globals, records,
patterns or certificates. Neither the model nor its results enter `Verified`.

An omitted `?{d : D}` and `evidence` checked against `D` make the same
[request](src/evidence.rs). An explicit `?{value}` checks against that
parameter's domain in declaration order. Only propositions use evidence
products in replay. Named record interfaces, record families and user-defined
inductives use ordinary inferred products. [Dictionary search](src/dictionary.rs)
may propose constructor applications for indexed witnesses, including a
uniform type argument determined by a unique match. Replay checks those terms
like handwritten applications; neither search nor its choice of an argument
is a proof certificate. Other automatic requirements are rejected.
`<-` proposes applications of the
[checked family operations](src/monad.nk) to continuations. Specialization
returns small records, not records of polymorphic fields. Neither the search
order nor the monad laws are kernel assumptions. There is no new primitive,
erasure rule, trusted signature or runtime lookup.

For concrete `Std.Defaults.Complete` and `Std.Defaults.Deep` requests, the
[elaborator](src/defaults.rs) checks the labels and field types of both
sources and proposes a function for a private constructor declared in
[Std.Defaults](../../Std/Defaults.nk). It uses ordinary product projections,
shared lets and constructors. Replay rechecks the function at the declared
source and result types. Precedence, completeness diagnostics and rejecting
unused invalid defaults are elaboration policy, not additional kernel rules.
Abstract requests still pass evidence through the ordinary telescope.

A single record pattern without constructor tests introduces local projections
from one lambda parameter. In a constructor match, the [elaborator](src/records.rs)
expands record patterns against the actual payload into `Wrap`, `Join`,
`Cons` and `Prove` patterns. Unselected paths become wildcards. Ordinary
coverage checking and lowering handle the expanded patterns; there is no
record case rule in replay. A `{...}` pattern expands to bindings for the
remaining known labels before either path. It adds no runtime enumeration
or new source of dictionary candidates. Record-family methods abstract
their live type arguments so each use can specialize independently. Unused
type parameters share the first live type, or the empty product if the
field's type mentions no parameter. Concrete field access uses the
[checked product projections](src/product.nk); for abstract rows the
elaborator can propose a call to a directly imported `Std.RecordGadt.view`
with the same dictionary search as a written call. Neither field presence
nor its type is a kernel assumption.

Ordinary record syntax and the monad dictionaries use the same private
`Row` and `Cell` declarations regardless of imports. `Fact` stores a proof
without resizing it; `Fork` bounds the depth of wide rows. The frontend
constructs the label index and payload in the same order. This correspondence
is a library invariant, not a theorem about every inhabitant of `Row`:
`Wrap` is private. The bundled row module can use the constructors, but a
workspace file cannot introduce those bindings. Replay checks the resulting
applications, including the freshness evidence for `merge` and `insert`.

**Record representation.** Since the [removal of primitive records](#removal-of-primitive-records),
all records are GADT products, including those in bundled libraries, mixed
inputs and host signatures. There is no record-specific conversion rule or
compact shortcut. The [product host signatures](src/product-host.nk) are
admitted only after replay checks the product declarations. `linuxX86_64`
takes a list of routine products, each containing a list of token products.
`independent` returns a product directly, with no implicit conversion or
extra `bind`.

The evaluator, text specializer and native continuation runtime use the
[same constructor layout](../eval/src/residual/product.rs) for the two results.
`Wrap` contains two `Cons` cells followed by `Nil`. The cells retain the
labels `first` and `second` in that order. Type indices are erased, and a
suspended payload need not be forced to construct the pair. These execution
conventions are not part of conversion or proved in Lean.

The normalization schedule changed, not the set of equations. Ordinary
applications inspect the visible lambda prefix without spending fuel on
the head. If the body is meta-free and the binder has no free occurrence
in it, the argument is zonked but need not compute. It remains in the spine
for ordinary substitution or a partial result. Other arguments still reduce
before the head. [Demand during conversion](../../docs/DEMAND.md) explains
why this is not permission to skip argument checking. Consecutive beta steps
use the same capture-avoiding substitution and share one argument spine.
[Unchanged application subtrees](../../docs/SPARSE-SUBSTITUTION.md) may
retain their storage during substitution, not skip checking or reduction.
Inert heads do not consume unfolding fuel; reductions in
their arguments still share the depth and step limits. A suspended lambda
costs no step until applied. A `Pi` has no head step; both domain and range
use the same budget. A direct, saturated non-fold recursor first reduces
its scrutinee; selection costs a step only if a branch fires. A stuck or
exhausted application retains its full spine, including any arguments
after the scrutinee. See the [M12 review](../../docs/MATHLIB-M12.md), [rule
audit](../kernel/AUDIT.md), [exhaustion test](../kernel/src/normalize.rs)
and [Rust/Lean projection judgments](src/kernel/crosscheck.rs). The Lean
comparisons cover modeled beta equations and projection results, not Rust
resource bounds.

After evaluating arguments the reducer can retain an [inert leaf](../../docs/INERT-HEADS.md)
when prediction already observed a missing let or missing definition
(other than compact zero). This is not a rule for reducing the whole
application. Keep the head depth visit, negative dependencies and all
application dispatch. See the [review](../../docs/INERT-HEADS-REVIEW.md).

[Repeated demands](../../docs/REDUCTION-REUSE.md) may reuse a completed
reduction of an exactly equal application. The [candidate index](../../docs/DEMAND-INDEX.md)
samples a bounded path in the last argument; collisions must still pass the
full structural comparison. A hit must charge the same
steps and fit the full depth trace at its new site. Exhaustion, fresh IDs,
a comparator allowance or populated relevant literal caches exclude a
trace. See the [trace review](../../docs/REDUCTION-REUSE-REVIEW.md).

A [declaration scope](../../docs/DECLARATION-DEMANDS.md) can retain such
traces between normalizations, **never** the budget or a typing judgment.
This requires deterministic hooks and a fixed meaning for every lookup,
including misses. Keep computation and elaborator laws separate. Clear
both tables on every solution or let change, including restoration. Rigid
locals have no reduction assigned by the typing stack. The tables end
before global writes and on error. Kernel replay starts independently;
seeds, proposals and replay logs cannot import traces. See the separate
[scope review](../../docs/DECLARATION-DEMANDS-REVIEW.md).

The practical boundary is what can make replay accept a judgment, not the
size of the Rust crate. A new library predicate should need a checked
definition and proofs, and possibly a way for elaboration to find them.
It should not need a new certificate rule. Similarly, a new recipe shape
can be a checked adapter without giving the kernel another host operation.

The [inventory](#remaining-trust-inventory) distinguishes three reasons to
keep Rust here: rules needed to check those definitions, compact operations
that avoid expanding literals or repeated proofs, and observations that
require access to a representation or the host. Moving a fast path to the
evaluator alone would not solve the cost of conversion on the same inputs.
Conversely, a checked specification does not remove a fast path from the
trusted base if replay actually uses it.

## Reduced replay

Kernel XXIX moves the declaration checker, conversion, elimination, compact
integer step compiler and primitive classification into the separate
[`naktam-kernel` crate](../kernel/Cargo.toml). Its direct dependencies are
`naktam-core`, `num-bigint` and `anyhow`. Core shares syntax data types;
the kernel does not invoke a parser, elaborator, search or lowering pass.
`cargo test --locked -p naktam-kernel` exercises raw submissions with no
frontend. The verifier enables `test-support` only as a dev dependency for
white-box probes of the same checker. `Verified` remains private to construct.

The low-level API is **relative to a trusted seed**, not a validator of
arbitrary Rust `State` values. `Kernel::new` takes its own snapshot, omitting
locals, cached results, entry and pending signatures. Production supplies
the admitted prefix, never the user's elaborated globals. Trusted bootstrap
still selects the assumed declarations, seals theorems and authorizes
compact equations. Moving the checkers across a crate boundary removes no
rule, assumption, recognizer or shortcut; no library policy changed.

The CLI, editor analysis, linked modules and bootstrap use a single checker.
`check --reduced` and `verify_reduced` remain aliases. There is no alternative
replay implementation, including in tests. The kernel rejects residual patterns,
recursive self-references and evidence slots. Even reflexivity must be an
explicit `#proof`, checked by conversion.

An in-process [module replay session](../../docs/MODULE-REPLAY.md) owns
ordered logs of independent kernel admissions at a single seed. It can
reinstate imported signatures and definitions only at the same position in
an unchanged module prefix, with identical pre-erasure terms, the same
[private allocation offset](../../docs/BINDER-REPLAY.md) and matching earlier
writers of every observed or potentially written name (including misses).
The initial reservation can move for qualified imports only when fixed IDs
fit and both allocation intervals are bounded. Submitted binder IDs must
still match exactly. The kernel regenerates adapters in the current run.
Other modules can rejoin after an edit. The kernel records its own
reads, not the elaborator's dependency graph. The entire ordered submission
still enters replay. Input shape changes invalidate all reuse. Data and
entry code are checked anew. No session state is
serialized. [Compiled proposals](../../docs/ARTIFACTS.md) are elaborator
inputs only: their private producer receipts protect source fidelity, **not**
typing, and a new process has no admitted imports. Bootstrap, sealing and
lowering candidates do not use either cache.

The [submission](src/submit.rs) supplies declaration headers and input keys,
plus proposed types, signatures, definitions, recursor layouts and entry term.
Headers contain names, spans, parameter counts and constructor order, not
source expressions. The submission has no local context, binding roles,
proof table, unifier, search indexes or cached reductions. Replay owns a
dedicated `Environment` with plain global types and a fresh
snapshot of the computational declarations. It cannot store elaboration
bindings, solutions or theorem rewrites. Both passes use the same conversion
implementation; only elaboration implements its resolution, pattern and
rewrite hooks. Compact computation, including successor offsets, stays
enabled once its dependencies are checked. The local stack holds only fresh
IDs and checked domains. For the grouped manifest proofs, a checked let
applying `#list.blocks` may cache a fully reduced literal text list until
the binder leaves scope. The head is just a cache hint, not a reduction
rule. Other `List Text` bindings are not normalized speculatively; their
definitions remain available to conversion like other lets. The temporary
candidate probe used by elaboration never supplies this environment.

[Logical reduction](../kernel/src/normalize.rs) owns beta, recursor
selection, reflexive substitution, unfolding depth and fuel. The separate
[representation dispatcher](../kernel/src/representation.rs) sees declaration state,
not the checker. It returns a value, a step to reduce, a neutral application,
or a checked body to unfold. Open list spines can unfold; a stuck element
comparison cannot retry by unfolding. The supplied callback retains the
caller's mode and bounded budget. Literal manifest caches are separate for
ordinary computation and elaboration with laws. This split removes no
trusted reduction, recognizer or signature; the dispatcher can still affect
conversion, even when only replay calls the logical rules.

The [export traversal](../core/src/term.rs) moves admitted definitions, entry and result type into
`Code` (`Term<Final>`). The three draft-only variants require an uninhabited
payload in this phase. Export rejects a residual even inside an annotation;
the evaluator has no runtime recovery path for such terms. Only final lambda
binders carry argument usage. The submission cannot supply it, and neither
typing nor conversion consults it.

`Kernel::validate` and `ReplaySession::validate` provide the unit-valued
result used by `check` and editor analysis. They share `recheck_with` and
all replay judgments with `recheck`; only the private post-replay finisher
differs. [Export validation](../../docs/CHECK-EXPORT.md) checks a sufficient
condition on the **admitted** environment. No draft nodes in the inputs to
kernel computation means none in normalized definition types either. Any
uncertainty runs full export and discards the executable. Neither a failed
check nor a caller-supplied callback can publish admissions. The new trust
obligation is the [closure argument](../../docs/CHECK-EXPORT-REVIEW.md)
and completeness of the failure inventory, not a new conversion rule.
Only full export can supply the executable inside `Verified`.

Lowering and proof expansion are incomplete. Failure to construct an explicit
term is not evidence of an invalid source judgment.

## Declaration boundary

The [rule-by-rule audit](../kernel/AUDIT.md) maps each admission, typing
and conversion path to regressions and proof gaps. Kernel XXX removes
`Kernel::opaque`, which accepted a detached signature from bootstrap.
`recheck_sealed` consumes the entire batch and returns the replayed signatures
only after forming them again without transparent batch bodies. This narrows
an authority, not a logical rule. No accepted source syntax, primitive count,
compact shortcut, or execution binding changed. The trusted seed, arithmetic
alias selection and contract authorization remain Rust responsibilities.

Kernel XXXI adds [ordered batch correspondence](../../formal/Naktam/Batch.lean)
for the logical fragment. The interface is checked opaquely and implementations
are checked after substitution. `Batch.client` proves that a client typed at
the opaque interface stays typed after inserting the implementations. Rust
fixtures cover real sealed clients as well as invalid orders and false proofs.
Slot projection, namespace checks and bootstrap publication remain outside
the proof. No production rule, signature, recognizer or shortcut changed.

Replay checks the item sequence, not the frontend's name tables. It records
runtime definition order as each body is admitted, including the libraries
retained after bootstrap. A generated fold adapter lives in conversion only;
execution uses its checked fused layout. Sealed batches do not publish their
bodies. Replay rejects duplicate input keys and an entry application without
`main`. Both the evaluator and Nix backend use the exported key sequence,
not source metadata. `Verified::program` remains available for inspection.

For a derivation-only manifest, `#inputs` still denotes the entire indexed
map. When a manifest includes a `Store`, the [entry checker](../kernel/src/lib.rs)
checks a product built over one symbolic handle per input. The user's `main`
retains its original signature and body. The [shared term builder](../core/src/product.rs)
fixes each `#input:i` by manifest position, not sorted label position. Replay
reconstructs both the product type and the exact argument from keys and
kinds, so even two `Store` slots cannot be exchanged by an entry proposal.

For wide mixed import blocks the [elaborator](src/records.rs) shares the
unpacked product and its fork projections with ordinary local bindings.
The remaining reads traverse the small cell chains at the leaves. No
projection table crosses the replay boundary. [Replay of sequential lets](../kernel/AUDIT.md#replay-of-sequential-lets)
checks every binding, including unused readers.

The [dictionary index](src/dictionary.rs) tests annotated locals for the
same nominal heads as signed definitions. It records changes to the set of
visible candidates as bindings enter and leave scope. A noncandidate can
still hide a candidate by name. Each request snapshots the visible IDs at
its source position, **including other interfaces** needed by prerequisites.
Resolving it later does not consult the then-current visibility set. Search
and its index still propose ordinary terms, never replay assumptions.

The slots are not a primitive family or an operation for looking up inputs.
Only the canonical explicit argument receives their types, after a collision
check and until ordinary checking of the constructors finishes. They cannot
be used in a declaration, a hidden argument or a proof. A direct store and
a selected output both have type `Store`; the exported input metadata, not
that type, distinguishes their identities. See the [entry audit](../kernel/AUDIT.md#mixed-input-entry).

Host and sealed batches stage their signatures before publishing any. The
kernel derives host erasure masks from the checked telescopes. An invalid
later declaration cannot publish a partial batch or an orphan mask.

Each signature must precede exactly one declaration in that batch. Definitions
cannot replace preceding globals, primitive operators or internal markers.
A program can repeat a bundled data declaration (for example `Maybe`),
but its family, constructors, handler order and eliminator layouts must
agree with those already admitted. Opaque interfaces and programs reserve
fresh binder identities from the terms themselves, not a supplied counter.
Replay opens local definitions and binders with fresh identities, so they
cannot rewrite an unrelated binder in a global or expected type. It checks
scope and rejects shadowed identities on the original tree before opening it.
Substitution renames a lambda or product binder if it would capture a free
local. This also matters without malformed input: two uses of the same
proposition family can put one copy of its binder under another.
These checks establish properties of the submitted core, not that parsing
or linking preserved the programmer's intent.

Application checks each argument before using it to specialize the result.
Replay consumes a visible product one binder at a time rather than repeatedly
normalizing the whole remaining type. An anonymous binder (ID zero) cannot
occur as a local, so its result needs no substitution. Hidden products and list
types are exposed by bounded normalization when
needed. Conversion and evidence checks still compare against the specialized
goal, not just its outer form.

## Evidence boundary

[Search](src/evidence.rs) proposes a [derivation](src/proof.rs). An
elaboration-only `Certificate` ID marks where to insert the resulting term.
[Expansion](src/lower/proofs.rs) replaces slots with ordinary terms before
moving any binders. A local slot becomes the original variable, an equality
path becomes theorem applications or explicit substitution, and list and
order proofs become theorem applications. The kernel checks these terms against the actual goal, not a
claim made by search. For example, a division requires positivity of the
actual divisor, and a static map read requires membership at the actual key.

Reduced replay requires expansion in signatures, constructor types, inferred
types, definition bodies and entry arguments. A bare `#proof` can establish
only reflexive equality by conversion. Outside erased induction, standalone
proofs use sealed theorem heads, including a [checked identity wrapper](src/lemmas.nk)
for local hypotheses and substitutions. This stops the evaluator before
forcing proof arguments. Unsupported slots are rejected, never reinterpreted
under a new telescope. The kernel has neither the theorem index nor equality
search templates and does not rerun search.

### Sealed theorem applications

An `Apply` proposal names a sealed proof, selects the arguments of the
goal or one of its operands, and supplies a derivation for each remaining
premise. For `(x * y) > 0`, the product theorem takes the arguments of
operand zero, namely `x` and `y`. Search uses the signature of `*` to
identify those arguments. Replay checks the resulting theorem application,
including the actual terms `x` and `y`, like any other application.
[Mutation tests](src/kernel/tests.rs) replace the submitted witness even
when the goal would still be provable by search.

Search indexes these theorems by their conclusions, looking for leading
parameters in order in `P x y` or `P (f x y) z`, allowing fixed trailing
literals. This includes the normalized `n + 1` in `successorPositive`. This is a heuristic, not a
new inference rule. Replay never consults the index. Neither pass needs to
name the introduction lemmas for comparisons, sums or products.

### List evidence

[All and Member](src/list-proofs.nk) recurse on the checked `List` declaration.
`All` uses propositions encoding truth and conjunction; `Member` uses falsity
and disjunction with an equality at the head. During bootstrap the predicates
are transparent while checking their introduction and projection proofs.
After replay the checker verifies the exported types again with the bodies
hidden. This keeps large manifests compact and prevents clients from depending
on the encoding. `Requires` simply applies `All` to a membership predicate.

Search identifies the position of a member, the position of a projected
fact, or the proofs of the individual `All` premises. Expansion uses `here`
and `head` at a selected position and `empty` and `prepend` for short `All`
proofs. The checked Naktam lemmas `weakenBlocks`, `suffixBlocks` and
`joinBlocks` handle longer sequences, including the intermediate applications
of `weaken`, `suffix` and `join`. `joinBlocks` takes an `All (All p)` proof
about the blocks. Conversion computes [blocks and prefix](src/list-prefix.nk)
on the actual arguments. Changing even an unrelated key changes the goal.
There is no trusted slice operation or membership-specific replay rule.

A group has at most 16 blocks of 16 elements. Each group binds the next
suffix with an ordinary let applying `blocks` to its local tail. This gives
linear stored list syntax for a single traversal with fixed parameters and
bounded element proofs, **not** linear conversion time or peak memory.
Both the 65,536-unit expansion budget and a 32-group nesting limit apply.
[Tests](src/kernel/tests.rs) count literals in a 6,000-position proof;
[CLI tests](../cli/tests/soundness.rs) exercise all three operations and
reject over-budget expansion.

### Natural order

The four infix relations are [sealed predicates](src/order.nk) of type
`Nat -> Nat -> Prop`. Strict order matches on the truncated difference:
zero gives falsity and a successor gives a reflexive equality. Non-strict
order requires a zero difference in the opposite direction. The `>` and `>=`
introductions take the operands and one equality proof. For `5 > 2` that
equality is `NatSucc ((5 - 2) - 1) === 5 - 2`. Search tries reflexivity
and replay checks it again by conversion. There is no predecessor or
comparison result assumed by the kernel. The `<` and `<=` theorems take proofs
of `>` and `>=` at swapped operands. Thus `0 < x * y` can reuse the same
proof of positivity as division, including local premises. Proof search
only tries these conversions in one direction. Separate theorems weaken
strict comparisons to non-strict comparisons by recursion on the operands,
and turn equality into non-strict order by substitution. These are Naktam
proofs, not properties assumed by the search algorithm.

### Natural arithmetic

[Addition, multiplication and truncated subtraction](src/naturals.nk) and
the [quotient worker](src/arithmetic.nk) are structurally recursive Naktam
definitions. [Lowering](src/lower.rs) compiles all four to nonrecursive
`recNat` applications. Subtraction and quotient have function-valued motives;
the other operands are supplied to the induction hypothesis.

[Bootstrap](src/arithmetic.rs) compares the admitted types with the
[integer calling conventions](src/integer-layouts.nk), including the exact
refutation required by quotient. It then replays [ten Naktam equations](src/natural-steps.nk)
and independently requires each pair of endpoints to be convertible on
rigid variables. For example `x * NatSucc y` must reduce to `x * y + x`
without a Rust multiplication rule. Neither compact arithmetic nor theorem
rewrites are enabled for these checks. `NatZero` and `NatSucc` on concrete
literals still use the literal representation.

Only the seven binary equations supply computational templates. Each input
is a variable, zero or a successor of a variable. Each parameter occurs once
on the left, so checking the four zero/successor pairs suffices to rule out
gaps and overlaps. For quotient these pairs refer to dividend and countdown;
its equations check the literal implementation's contract only. The right
sides contain only arithmetic applications, literals and bound parameters.
Replay and elaboration share the immutable templates, not the proofs. They
substitute operands simultaneously, so a caller's local cannot be mistaken
for another template variable. If no constructor is visible where a step
needs one, the named application stays neutral. The fixed contracts, their
interpretation and the compact operations remain trusted; a different
contract need not specify the same machine operation.

[Six checked proofs](src/natural-laws.nk) supply the other directions:
`0 + x`, `0 * x`, `x - 0`, `x - x`, `1 * x` and `x * 1`. Bootstrap compiles
their checked statements, not their names, into a private table. The left
side must be a binary arithmetic operation on a single parameter (possibly
repeated) and optional literal. The right side is the parameter or a literal.
The matcher returns both the substitution and the result, so selection and
proof generation cannot disagree about which operand a theorem uses. Other shapes stop bootstrap. No rule is active
during bootstrap replay; user proofs cannot extend the table. The proof
bodies are not exported. Private `#law` signatures let the elaborator emit
ordinary theorem applications for direct equalities such as `x - x === 0`,
including a reversed conclusion using symmetry. For nested expressions
such as `n + (n - n) === n` the elaborator can abstract one arithmetic
application at a time from the goal and use [pullProof](src/pull.nk) to reverse the law. It does not move the hole across binders. Each motive and proof is
checked, with at most 16 proposed steps. For dependent types, the elaborator
can transport the supplied value forward along laws in its inferred type,
then backward along laws in the expected type. For example `D 0` can supply
`D (n - n)` via `pull` on `subtractSelf n`. Exposing a function type this
way requires transporting the function before applying it. The order library explicitly
uses the checked subtraction results for equality and nonzero elimination.

`nf` and `defeq` are computational. In particular `x + 0` computes to `x`,
whereas a rigid `0 + x` does not. `simplify` explicitly opts into checked laws;
`compatible` tries computational equality before allowing that simplification.
Product comparison, lambda opening and compact list callbacks preserve the
selected mode. Manifest caches are separate. Only elaboration may use the
law table; the kernel calls `nf` and `defeq` and never imports these rewrites.
[Laws.lean](../../formal/Naktam/Laws.lean) proves that a modeled constructor
step and the six rewrites preserve evaluation, and that transporting through
equal simplified indices and back preserves a dependent payload. This is a
semantic model, not a proof of the Rust matcher or witness search.

Only a complete contract batch publishes integer operations. Conversion looks
up the contract, and executable export projects the same table to operation
tags without equations or proofs. Without contracts, even definitions with
the four expected names unfold ordinarily. This removes the evaluator's
independent name test. Both consumers now use [one literal dispatcher](../core/src/compact.rs)
for saturation, operand selection and computation. All four shortcuts still
contribute to logical trust; neither signatures nor library definitions changed.
[Lean](../../formal/Naktam/Arithmetic.lean) proves `literal_correct` against
the modeled recursions, including neutral operands and arity mismatches.
Symbolic successor equations for `+`, `*` and `-` use the checked definitions;
large literal offsets and factors with a neutral operand stay compact.
[Tests](../cli/tests/core.rs) compare both paths with an ordinary copy of
the definitions. The use of these equalities in conversion, its termination
and agreement with the big-integer implementation are still trusted, not
formally verified.

Infix arithmetic and order use ordinary application checking. `/` selects
[divide](src/prelude.nk), whose local `n > 0` evidence is converted by the
checked `nonzero` theorem into `(n === 0) -> (r : Prop) -> r`. This is the
actual third argument required by the quotient worker, not a Rust typing
rule. Its fourth argument counts down from `n - 1`. Each successor of the
dividend consumes one step. At zero on the counter the worker counts a
complete group and resets the counter. Bootstrap checks all three defining
equations with the shortcut disabled, including the reset at a symbolic
divisor and the step at an arbitrary remaining count.

For a counter `k`, the first group needs `k + 1` units and all later groups
need `n`. The compact implementation uses big-integer division directly
when `k + 1` is `n`, and accounts separately for the first group otherwise.
Conversion leaves partial and symbolic applications neutral, and neither
conversion nor execution performs integer division by zero. This optimization
is still trusted; checking the recursive equations does not prove the Rust
implementation correct.

### Removal of primitive records

Kernel XXV originally used two paired-label operations: `#row.write` on
schemas and `#row.transfer` on record values. Removing the latter reduced
the host interface to 31 assumptions and 21 executable bindings. Once the
last mixed input adapter was gone, the private schema library, its `Schema`
and `Record` carriers and the `#row.schemaKeys` and `#row.write` operations
could all be deleted. The [registry](../kernel/src/interface.rs) now admits
**26 assumptions**, with **21 executable bindings** and **two host reductions**.
The four integer and two list shortcuts are unchanged.

Neither draft nor executable [core syntax](../core/src/term.rs) has `Row`,
`Record` or `Proj` variants. [Record elaboration](src/records.rs) builds
ordinary terms even during bootstrap. `#product.Row` is the name of a
[checked inductive family](src/product.nk), not a kernel rule. A `Cell`
requires its value type at `Type`; `Fact` takes a proposition instead.
Projections instantiate checked functions at the actual label, element type
and remaining payload. Their computation uses the ordinary recursor rules.
No selection through schema writes or projection from a primitive value
remains. `Schema` and `Record` are ordinary available source names.

[Replay tests](src/kernel/tests.rs) check that the removed operations have
no primitive authority or reduction, that projections require all three
parameters, and that a long alias cannot hide a large type in a product.
The [cross-check](src/kernel/crosscheck.rs) elaborates record literals,
projections and overlays, replays the definitions and compares their
normalized cells with the [Lean reference](../../formal/Naktam/Rows.lean).
The reference models field lookup, not the Rust compiler or runtime sharing.

## Inductive declarations

The [elaborator](src/inductive.rs) generates eliminators. The
[declaration rechecker](../kernel/src/data.rs) does not call that generator.
It checks the family and constructor types, opens them at fresh rigid variables,
and verifies uniform parameters, direct strict positivity, result indices and
the distinction between hidden and explicit fields. For each constructor
it records one slot per argument in application order: hidden, ordinary
or direct recursive child. Replay derives both the evaluator's visibility
mask and the recursor's **explicit** child positions from these slots.
It never imports the elaborator's slot table. Non-indexed recursor
conversion uses the slots without reopening the constructor type.

The kernel consumes the dependent elimination schema at two sorts, one binder
at a time. `rec` and `induct` keep the
original fields and append a hypothesis at each child's own indices; their
motives return `Type` and `Prop` respectively. The branch must conclude at
the actual constructor applied to those fields. The final binder is the
scrutinee, and the conclusion must use that same scrutinee.
During reduction of an indexed recursor, each field is substituted while
later fields are still bound. This keeps an earlier argument free even if
its identity coincides with a later field of the constructor.

The private `#family.D` fixes the result to `Type` without a motive binder.
It keeps the original fields and appends one `Type` hypothesis per child.
Each handler must itself produce a small type. `#familyTable.D` uses the
same telescope with fixed result `Nat -> Type` throughout, including in the
child hypotheses. Neither takes a user-supplied motive. Replay independently
withholds **both** eliminators if any field is large, except for a hidden
variable literally repeated as a result index. Uniform parameters are fixed
before this test. Conversion uses the checked child positions and indices;
evaluation erases these eliminators. This is a trusted restriction on
type-valued elimination, not an application of `recD` with `Type : Type`.
The [Lean model](../../formal/Naktam/Inductive.lean) proves formation of
both signatures for its non-indexed declarations and excludes resizing for
typed handlers. It does not verify Rust's eligibility test.

The checker compares the opened parts of the proposed signature directly
against this rule. It does not normalize an unverified proposal (which could
erase a bogus ascription) or run evidence search on normalized indices (whose
original evidence arguments were checked in the constructor's scope). This validates the
generated signatures, not the metatheory of the elimination rule itself.

`fold` (including `iterNat` and `iterList`) is an ordinary checked definition.
Replay regenerates a constant-motive `rec` adapter from its own layouts,
checks the proposed interface against the opened constructor domains, checks
the adapter against that interface, and installs the body. This avoids
re-inferring normalized field types that may have a stuck match as their head.
The adapter forwards nonrecursive fields, including hidden indices, replacing
each child in place with the corresponding appended hypothesis. Conversion
unfolds this definition; there is no primitive fold contraction. The evaluator
retains the equivalent fused calling convention for execution. The Lean model
checks the adapter equation on non-indexed constructor trees, not that runtime
optimization.

### Matching and coverage

[Lowering](src/lower.rs) compiles eligible definitions into `rec`,
`induct` or private type-family applications. A matching callback retains its telescope in an
annotation until inference solves its metas, even if the function receiving
it is a local variable. The compiler can also move uniform trailing binders
outside a split to keep the motive small. It splits the first remaining arm's first constructor
test, specializes compatible rows in source order and emits handlers in
constructor order. A later wildcard cannot bypass a stuck earlier test.
Forced implicits occupy slots but do not consume branch lambdas. A split on
`b` in `Mk : (b : Bool) -> T b -> D` can abstract the payload into the
motive `b => T b -> Result`, then pass the actual field to the selected
handler. Fields that depend on that payload move with it.

The elaborator still rejects non-exhaustive source matches. Replay needs no
pattern or coverage rule for a successfully compiled split: it checks the
ordinary application, including every handler. A constant motive may forget
a computed index only if the handlers work without that refinement.

For a root split on `D (n + 1)` with result `R` independent of the matched
value, [lowering](src/lower/transport.rs) can instead use the motive
`i => d => (i === NatSucc n) -> R`. The final application supplies reflexivity.
The zero handler derives a contradiction from the equality and the checked
nonzero theorem. If `R` depends on the predecessor `n`, a successor handler
at `m + 1` can first produce `R m`, then use predecessor cancellation and
`transport` (or `rewrite` for proofs) to obtain `R n`. The [private helpers](src/index.nk)
are ordinary definitions, not assumed signatures. A split can abstract
several natural and type indices, with a separate equality for each.
A type index uses substitution at carrier `Type`, not a small universe
parameter. Equal literal offsets cancel by [induction](src/offsets.nk), not by a new conversion rule.
The proof is sealed so conversion does not count down a large literal.
Nested transports restore the indices in reverse specialization order.
For [nested coverage](../../tests/coverage.nk), the outer `Packet` handler
receives `n === 1`. The split on its field `D n` applies the recursor to
that witness, not reflexivity. The `S` handler cancels `m + 1 === 1` to
supply `m === 0` at the next split. These facts stay local to the branch.
[Indexed.select_payload](../../formal/Naktam/Inductive.lean) models this
handoff at arbitrary depth for one family with a positive offset.
Neither a missing arm nor an index assignment from source coverage authorizes a judgment in replay.

For uncertain translations the elaborator tries the term in a disposable context;
that check cannot authorize anything in replay. A missing handler, a needed
transport, a large motive, a proof slot that may move, or exhaustion of the
translation budget can leave a `Case`. Replay rejects such residual terms.

Conversion selects the handler of a saturated recursor before reducing the
alternatives, so a nullary arm cannot force a second recursion tree. The
evaluator borrows the checked layout through partial applications and delays
handlers, including nullary host computations.

Export collects local occurrences in one pass, including those in types,
witnesses, erased substitution operands and extension fields. It isolates
the bound identity within each lambda body and product range, not the domain.
Each lambda records a byte of unused-argument bits for itself and the next
seven consecutive lambdas.
A non-lambda in the original tree ends the prefix, even if erasure exposes
another lambda. Missing bits never authorize skipping work.

The evaluator reads the actual closure's bits, without inspecting its body.
`recNat` and `recList` consult positions 1 and 2 respectively (zero-based),
before forcing the base or entering a loop. A predecessor can therefore
inspect one layer of a huge natural. For other recursors, after applying the
fields, each recursive child uses position 0 of the current closure. This
does not make ordinary applications or iterators lazy. The occurrence
collector and the choice of positions remain trusted for execution.
[Lean](../../formal/Naktam/Erasure.lean) proves independence of a discarded
argument in the pure model, not correctness of the Rust traversal or effects.

The [index rules](src/indices.rs) are used by elaboration only. They can read
types and allocate fresh identities, but do not call the elaborator's
[unifier](src/infer/unify.rs). Only fresh hidden fields and representatives
of refinable indices can be assigned. Repeated occurrences share a single
representative, and every assignment must point backwards in scope.
Inversion descends through injective heads and cancels known additive
offsets, not subtraction or arbitrary function applications.

Inversion returns a single ordered list of explicit fields, fresh hidden
binders and forced arguments. Only explicit fields consume source patterns.
An internal `#index` binds an existential; `_` skips a forced argument.
These markers guide lowering but never reach a replayed branch. A hidden
marker cannot discriminate between alternatives. Coverage excludes
only proved clashes. If inversion fails, the constructor remains a coverage
obligation and no partial substitution is used to prune nested branches.
The matrix check rejects on budget exhaustion. [Nested examples](../../tests/coverage.nk)
exercise mixed hidden positions, dependent children and wildcards.

### Structural recursion

The [source check](src/lower/history.rs) follows recursive constructor slots
and diagnoses non-decreasing calls, even in shadowed alternatives. Fixed
parameters are captured by the handlers; changing arguments move into the
motive. Independent index binders can occur anywhere in the prefix. Each
hypothesis is already specialized at its child's indices, and the outer
lambda restores the source argument order.

For a deeper call, a computational motive can return a [GADT product](src/product.nk)
of delayed results. Each child projection is itself delayed, so normalizing
the product does not demand every path. The empty path means the current result. For
`i :: tail` the handler projects `tail` from its `i`th child hypothesis;
only recursive slots count. The elaborator closes required paths under
suffixes. Missing children use the current thunk as a total default, never
selected by a matching path.

For a [dependent result](../../tests/dependent-descent.nk) `R x`, the field
at path `p` returns `R (follow x p)`. The elaborator builds `follow` from
recursors that stop at the current node on a missing child. A selector can
return [several small indices](../../tests/offsets.nk) and, if needed, the
descendant as nested `Sigma` pairs. Local projections keep the dependencies
between indices. Nested splits abstract the affected hypotheses along with
the fields they depend on. Replay must check each projected suffix's type.

For [deep proofs](../../tests/proof-descent.nk), the product `T` uses `Fact`
instead of `Cell` so each suspended proof stays in `Prop` while `T` is
still a type. To keep the motive in `Prop`, each induction hypothesis has
type `Hidden T`, defined as `(p : Prop) -> (T -> p) -> p`. The
[checked history library](src/history.nk) supplies `bind` to open each
child record inside the continuation and `hide` to return the new record. The final
consumer reads the empty path. No proof is eliminated into data.

[History.lean](../../formal/Naktam/History.lean) proves the path lookup
equation for uniform and dependent results and the continuation principle
for proof histories. It does not prove Rust's path selection, evaluation
order or source equations. [A regression](../../tests/descent.nk)
distinguishes child ordinals from hidden and plain fields.

For [deep type-valued results](../../tests/families.nk), a record would
have to contain `Type`. Instead `#familyTable.D` returns a selector. The
empty path gets slot zero, then the other paths in lexicographic order.
Each handler applies `#history.push` to suspended entries. Its checked
Naktam body uses `#family.Nat`; a nonempty path reads
the suffix slot from the corresponding child hypothesis. Missing children
and out-of-range slots default to `Nat`. Even a wrong slot must return a
small type. This checks typing, not agreement with the source equations.

The [bootstrap audit](src/audit.rs) requires no residual patterns or proof
slots in installed types and definitions and no self-references in bodies.
If a recursive definition cannot be lowered, elaboration fails before making
its body available to later definitions. Replay also rejects submitted
self-references independently. There is no recursive unfolding table.

### Dependent pairs

The prelude links [one pair declaration](src/pairs.nk) in four private
namespaces, resolving `Domain` and `Range` independently to `Type` or `Prop`.
Only the two proposition-valued ranges also get [certify](src/certify.nk).
This is finite specialization, not a new universe rule. The elaborator picks
an instance from the sorts in `Sigma` and supplies the inferred domain and
family to the matching constructor or projection. The kernel checks these
ordinary applications, including the implicit parameters and any evidence.
There is no pair-specific rule for checking, reduction or evaluation.

### Equality elimination

[The equality library](src/equality.nk), the [inverse wrappers](src/pull.nk)
and the arithmetic and order proofs import `subst`. The core
rule checks a carrier `A`, endpoints `x, y : A`, a
sort `S` (`Type` or `Prop`), `P : A -> S`, a witness of `x === y` and a
payload of type `P x`. The result has type `P y`. Conversion reduces this
application only at definitionally equal endpoints, even for constant
families. Only after replay, [executable export](../core/src/term.rs) replaces
each saturated `#subst` with its recursively exported payload. It still visits
the other six operands to reject residual drafts and collect local uses.
The evaluator no longer recognizes this application. This relocates one
execution rule; it removes no typing rule, assumed signature or conversion
shortcut. The [Lean model](../../formal/Naktam/Erasure.lean) proves that this
specific transformation preserves and reflects pure literal observations.

[Bootstrap](src/contracts.rs) derives erasure layouts only from the replayed
equality and inverse wrapper batches. The first provides `transport`,
`rewrite` and `cast`; the second provides `pull` and `pullProof` after `sym`
is available. Each body must return its last binder through one or more
substitutions, allowing annotations but no intervening computation. Every
earlier binder must occur in an erased position. The layout counts actual
lambda binders before the payload, not arrows in its potentially functional
type. A malformed batch fails bootstrap rather than silently forcing indices.

`Verified` carries these counts separately from host masks. Neither ordinary
definitions nor a submitted layout can extend the table. The evaluator
consumes one erased slot per argument, including across partial applications,
then returns the payload. This keeps a derivation used only as an index out
of the build graph without changing eager evaluation of ordinary arguments.
The [Lean model](../../formal/Naktam/Erasure.lean) proves the partial and
saturated projection results for pure terms, not the Rust layout derivation
or host effects. [Execution tests](../cli/tests/transport.rs) check the graphs.

Automatic equality search finds a directed path through local hypotheses.
For visibly small carriers, expansion applies the checked [symmetry and
transitivity proofs](src/lemmas.nk). For other carriers it specializes their
checked bodies and unfolds `rewrite` to explicit `#subst` with a `Prop`
motive. Replay checks the substitution, motive and both premises. At this
sort the carrier may be any well-formed type, including a proposition or
large family. It is checked by formation, never passed to `{a : Type}`.
`#Kind` is not a well-formed carrier or a motive sort. At sort `Type`,
computational transport still requires `A : Type` or `A` literally `Type`
(the cast case). Neither sort grants definitional equality from hypotheses.
The [Lean reference checker](../../formal/Naktam/Checker.lean) makes the
same distinction.

## Literal representation

The [initial data declarations](src/data.nk) use only the two sorts. They
pass through both checks before the primitive signatures are installed.
`check_host_layouts` then verifies constructor order and compares the types
with the [literal layout contracts](src/literal-layouts.nk) for storage,
comparison and optional hashes. Layout signatures are expectations about
existing declarations, never additional host assumptions.
For example, a list with `Nat` heads at every element type is a valid
declaration but would be an invalid representation for polymorphic literals.

The normalizer exposes one constructor at a time to the ordinary pattern and
recursor rules. `NatSucc n` computes as `n + 1`; `ListCons x xs` prepends when
`xs` is concrete. [Execution](../eval/src/eliminate.rs) installs only
computational recursors and folds. Integer and sequence loops require the
corresponding ordered pair of checked constructor names as well as the
compact value. All other families follow the generic field schedule, even
with two branches. A direct recursive child belongs to the same family.
No replay rule, assumed signature, checked definition or conversion shortcut
changed. Both compact loops remain trusted for execution. Lean proves their
pure iteration order, not the Rust implementations or forcing behavior.
[Conversion tests](../../tests/compact.nk) and [execution comparisons](../cli/tests/core.rs)
cover both compact and ordinary data.

### Boolean comparison and text

The elaborator indexes the [checked comparators](src/comparators.nk) by
their replayed operand type heads and arities. It accepts a binary comparison
on a closed carrier, or one on a unary family with a comparator for its
element parameter. Duplicate entries fail bootstrap. This replaces five
type-name cases in elaboration, not in replay. The hints are not submitted
to the kernel. [Negation and list workers](src/compare.nk) are checked but
not indexed: `pairs` has the same signature as `list`, and the assumed
prefix observation has the same signature as the text comparator.
Natural equality tests whether `(x - y) + (y - x)` is zero. This uses the
trusted compact arithmetic operations and one ordinary match, not a separate
comparison primitive. In particular `n == n` now reduces to `True` even for
an abstract natural, by the existing `n - n` equation.
The collection comparators take an ordinary function argument; replay checks
that argument even for empty collections. Unsupported types have no default
comparator. Neither `==` nor `!=` is a core proof or typing rule.

The checked `list` wrapper first calls `sameLength`, a specialization of
`pairs` with `x => y => True`. Only equal lengths need the actual element comparator.
This ordering matters for neutral comparisons and contextual text. It is
part of the library, not an extra conversion rule for unequal lengths.

[Bootstrap](src/contracts.rs) checks the [four constructor equations](src/pairs-steps.nk)
against one admitted comparison worker with the shortcut disabled. Each case
must compute by conversion on rigid arguments. The three empty-list cases
determine three Boolean results. For cons/cons, bootstrap requires a neutral
test of the two heads in order, recursion on both tails on success, and a
fourth Boolean result on failure. Swapping the comparator arguments in both
the equation and the worker does not authorize the loop.

The fifth equation relates `sameLength` to `pairs` on two independent,
unknown lists. Bootstrap also applies the specialization's callback to two
fresh, distinct elements and requires it to compute `True`. No Rust code
matches a lambda shape to authorize skipping comparisons. Bootstrap checks
coverage and discards the temporary declarations. The resulting table binds
both names to their roles and the same four results. Neither conversion nor
execution selects these roles by spelling. Submissions cannot set this table.
If the check fails, both paths use ordinary elimination.

For two compact lists, `sameLength` compares the stored lengths directly.
[ListOp::apply](../core/src/compact.rs) selects operands and dispatches both
roles once for conversion and execution, over vectors and queues respectively.
The `pairs` loop always visits the common
prefix in order, propagating a mismatch, stuck test or error before deciding
by length. Conversion unfolds the admitted definitions for partial applications
and open lists. Execution collects partial arguments but rejects non-list
operands at saturation. Errors never fall back to the checked worker.
Atomic `Nat` and `Text` literals need no reduction fuel.
Conversion gives only the outermost loop a small fixed allowance per position.
The two fast paths and the contract compiler remain trusted. Their terminal
policy now comes from the checked library, without any new signature or typing
rule. This is not a general mechanism for user-supplied rewrites. Conversion
alone does not establish the order of effects in an alternative implementation.
[Lists.lean](../../formal/Naktam/Lists.lean) proves that the modeled loop agrees
with any worker satisfying the four equations for any terminal table. It
also justifies the length pass and the equality wrapper with stuck comparisons.
The cross-check compares Lean with both optimized and ordinary replay, and
exercises the loop on all 16 tables. [Execution tests](../cli/tests/soundness.rs)
also compare an unoptimized copy, including errors from contextual text.

The remaining [scalar operations](src/scalars.nk) test a prefix and concatenate
a `List Text`. The text comparator itself calls the prefix test in both
directions: a proper prefix is not equality. The build policy
uses the same observation for its `__` rule. Interpolation is a concatenation.
Conversion only flattens literals. Execution preserves store references in
concatenation and rejects comparison of contextual text, even when a literal
part alone could decide the prefix test.
These two observations remain assumptions: comparing plain text must not
render store references, and joining text must not discard dependencies.
Kernel XXVII added no comparison primitive or reduction. At that stage there
were 19 assumptions, 10 executable bindings and six compact shortcuts.

## Known maps and host erasure

The [map interface](src/maps.nk) assumes only `probe` and `replace`.
`probe` calls one of two supplied functions: the hit branch receives a
value of the element type; the miss branch gets a refutation of `Member`
at the actual key and manifest. The host must serve every promised key.
The refutation has no valid argument at runtime and is represented by
an erased value, not a constructor of the empty type.

The [checked adapters](src/map-reads.nk) apply the probe to the actual map
and key and choose the return type and both
branches. Static projection requires a membership proof, returns the value
on a hit, and eliminates the empty family `Void` on a miss by applying the
refutation to that proof. Dynamic lookup needs no proof; it constructs
`Just` or `Nothing` itself. The evaluator has no separate rule for either
adapter. The kernel checks the adapter against the whole probe type, so
changing just the probed key invalidates an otherwise valid static read.

Kernel XXVI removes probe construction from elaboration. The elaborator
specializes the checked adapter's first (manifest) binder by capture-avoiding
substitution, not the map or key. Replay checks the entire specialized lambda
at its proposed annotation. This costs a copy of the adapter per use but
keeps the manifest in erased positions even under eager execution. A key
that computes a graph node is still evaluated exactly once.

The [shared layout](src/layout.nk) determines both the label list and the
payload type. `Field k rest` requires a `Cell`
with that actual label and the map's element type; `Branch` requires a `Fork`
with the corresponding subproducts. `Empty` requires `End`. Computing labels
by prepending into a suffix avoids a linear fold over each flattened branch.
The layout carries no values and is not a second record representation.

The elaborator proposes the layout from the patch's payload. Replay checks
`Requires (labels layout) ks` and the whole `Row (labels layout) (Payload a layout)`
against the same layout. A forged row with a matching label index but a
wrong cell label or type therefore fails. A key can be a variable with a
local `Member` proof. Proof fields are not cells of a map's element type.
`#map.replace` changes from `IIIPPEE` to `IIIPEE`: the separate `Uniform`
proof is unnecessary because the checked payload type enforces uniformity.
The host still gets just the original map and the original product. It must
preserve the manifest, unchanged bindings and sharing of suspended values.

The [Lean model](../../formal/Naktam/Rows.lean) proves `Payload.labels`,
`Payload.read` and `Manifest.replaceProduct` for indexed patches. [Execution
fixtures](../cli/tests/core.rs) compare static and dynamic reads after swaps,
noncanonical layouts and singleton updates. These are not proofs of the
Rust decoder, input fulfillment or Naktam elaboration.

At bootstrap replay derives a mask from every assumed telescope, including
all-explicit and type-only signatures. The [interface](../kernel/src/interface.rs)
classifies five carriers and twenty-one executable operations. Bootstrap
rejects unknown names before publishing a batch, then checks completeness,
uniqueness and explicit operand counts against the executable ABI.
The [evaluator](../eval/src/host.rs) receives operation tags and checked
masks, rather than choosing executable names. Conversion requires an
installed, saturated telescope and uses the same classification for the
two host reductions (prefix and concatenation).
A partial call borrows the remaining mask and
collects explicit operands in order. It skips implicit indices and evidence
before evaluation, so an inferred manifest mentioning a recipe does not
register a derivation. Dispatch occurs only at saturation. `#map.replace` and
`#nix.node` read labels from the product cells, never from an evaluated layout index.
This convention does not apply to ordinary functions, whose implicit
parameters can be relevant, or to compact implementations of checked code.

Kernel XXVIII removes a duplicate registry and restricts admission, not
any signature, logical rule, library definition or compact shortcut. The
[Lean model](../../formal/Naktam/Erasure.lean) proves that splitting a host
call preserves explicit operand selection and that its count is the number
of explicit slots. Counting cannot detect a changed domain or two exchanged
modes. The inventory test checks ordered modes. Neither justifies the host
implementations or establish that each assumed telescope is appropriate.

## Build boundary

The [identity change](../../docs/DERIVATIONS.md) replaces two carrier
assumptions with one family. [Kind](src/identity.nk) is an ordinary replayed
two-constructor inductive. Only the private `#identity.Handle` family is
assumed. `Drv` (producer) and `Store` (artifact) are checked compatibility
aliases in [the prelude](src/prelude.nk), not constructors or host signatures.
Do not confuse the producer alias with `Std.Build.Drv`, an editable recipe
record. The family has no eliminator or conversion rule. Its argument slot
is type-level only: the 21 executable masks and the native ABI are unchanged.
The raw types in the frozen inventory use the family and indices directly.

The [elaborator](src/host.rs) indexes [checked adapters](src/build.nk) by
the exact field names of their input GADT products. Only this private library
contributes entries. Ambiguous shapes fail bootstrap. Replay sees neither
the index nor a rule for selecting optional fields. Each adapter consumes
the specification once, projects the fields, supplies defaults and calls
the host. Only a noncanonical outer specification needs repacking. The
adapter registry identifies the field depending on the layout binder and
leaves its type open when guiding a literal. Its actual payload determines
the proposed layout. No product-to-schema coercion remains.

The private [node operation](src/host.nk) takes the environment product
`Row (labels layout) (Payload Text layout)` directly. The [shared layout](src/layout.nk)
requires `Text` at every cell. A single `AllowedKeys (labels layout)` proof
checks those same labels against the [environment policy](src/build-policy.nk),
which rejects reserved names and the `__` prefix. Even a direct call
cannot supply an unrelated list of keys or hide a non-text cell behind an
allowed label index. There is no Rust list of reserved names in the kernel.

The slot mask changes from `IPPEEEEEEE` to `IPEEEEEEE`: the layout replaces
the schema, and the separate `TextFields` proof is gone. The seven runtime
operands are still the name, system, builder, argument list, environment,
optional hash and output names. Both runtimes must read the actual cell
labels and preserve the dependency context when forcing each text value.
The private [text prefix operation](src/scalars.nk) still reduces during
conversion. `.out` on a derivation renders `output d "out"` as contextual
text. Rendering a `Store` is one-way. Neither text nor a record can create
a reference.

The kernel checks that primitive and host signatures are closed, well-formed
types. It assumes that the host implements them faithfully. It does not prove
that the policy rejects every attribute a particular Nix version may reserve,
that a builder is safe, or that a supplied hash matches downloaded bytes.

The [checked reference eliminator](src/prelude.nk) obtains the bytes of
its own `Store` before applying the stored decoder. Codecs do not receive a
store handle from the decoder input. An external artifact may be malformed;
`load` fails instead of manufacturing an inhabitant of the target type. User
codecs need not be injective, canonical, or inverses. The versioned envelope
and standard codecs are checked library functions, not conversion rules.

The private `#nix.workspace` interface accepts no recipe attribute record.
Only the embedded `Std.Scope` and `Std.Bytes` modules can name it; user
workspace code cannot name that primitive or the capability constructor.
The callback can return only octets and the boundary only a producer.
`Std.Bytes` uses a private single-operation callback followed by a read of
its output. The evaluator and native compiler can fuse this checked pair
into a member read on the original `Store`. The library checks relative
names; the builder must enforce directory and regular-file checks without
following symlinks. Tool permissions and path roots are checked in the
library; scope validation and publication are runtime obligations. There is
no additional conversion or proof rule.

The [native compiler](../eval/src/residual.rs) closes over replayed code,
masks and captured values, not syntax or concrete input paths. Its embedded
runtime, big-natural arithmetic, calling conventions, Nix placeholders and
RPC registration are trusted for execution, not proved equivalent by the
Lean cross-check. Only explicit registration links the builder. Dynamic reads
expand the graph inside Nix, never during type checking or graph inspection.

## Remaining trust inventory

### Frozen interface (Kernel XXXII)

The low-level replay surface is relative to the trusted seed described above.
Program replay takes only a `Submission` (headers, symbolic input shape,
types, signatures, definitions, proposed layouts and entry). The kernel
constructor, disposable candidate check, bootstrap assumption/mask methods,
and the three consuming replay methods are the reviewed `Kernel` entry points.
Individual reduction steps and their fuel are private. No raw proposition
installer is available. `test-support` exposes probes only for the verifier's
development dependency; it is not part of the production call graph.

- The [surface test](tests/kernel_api.rs) parses the Rust declarations and
  compares them with [surface.txt](../kernel/surface.txt). It covers the
  checker methods, submitted and exported fields, trait hooks, operation and
  core-term variants, the shared input product builder and simple string
  literals used as rule heads. It discards function bodies after collecting
  literals. It is a change alarm, not a semantic diff: changes inside methods,
  computed names and macros still need review against the [audit](../kernel/AUDIT.md).
- The [definition access test](tests/definition_access.rs) separately flags
  changes to direct uses of raw definition, family, constructor and recursor
  maps and the kernel's global type map. This guards the experimental
  elaboration trace, including disposable lowering checks, not kernel
  acceptance. Replay never consumes the trace.
- The [bootstrap test](src/audit.rs) independently locks [assumptions.txt](../kernel/assumptions.txt)
  against the actual admitted types, primitive classes, four integer tags,
  two list plans and five erased prefixes. `$0` denotes the nearest binder,
  counting even anonymous products. Equal slot counts do not excuse a change
  of domain, result, field schema or dependency.
- The [dependency check](../../crates/xtask/src/kernel.rs) runs standalone kernel tests,
  checks the crate graph and excludes test probes from production. The full
  gate is `nix develop .#formal -c cargo xtask verify`.

Review any proposed expansion before updating either snapshot. Explain why
checked Naktam cannot express it, update the rule audit and this inventory,
add negative tests and a reference comparison, then rerun the gate. No
snapshot is an input to replay. Freezing these boundaries removes no
assumption or computation shortcut.

This is an inventory of the prototype, not a claim that every row is
fundamental. [Primitive signatures](src/primitives.nk) are assumptions;
[prelude declarations](src/prelude.nk) and [lemmas](src/lemmas.nk) are checked.
The latter are exposed only as opaque proofs. Some rules have no signature.

### Assumed signatures

These are the entire set of globals admitted through `Checker::assume`.
The [bootstrap audit](src/audit.rs) compares the installed names and argument
modes with this table, checks the runtime erasure masks and accounts for
all other prelude globals. `E` is explicit, `I` an implicit index, `P` a
proof argument, and `-` means no arguments. Only `E` is evaluated in host
calls. The signatures live in [primitives](src/primitives.nk),
[scalars](src/scalars.nk), [maps](src/maps.nk),
[product host operations](src/product-host.nk) and [host](src/host.nk); the
table is a regression check, not an input to replay.

| Primitive | Slots | Why the interface remains |
| --- | --- | --- |
| `Build` | `E` | Opaque computation; no elimination or conversion rule. |
| `pure` | `IE` | Suspend a checked result without allocating an object. |
| `bind` | `IIEE` | Sequence checked closures without exposing a result outside Build. |
| `independent` | `IIEE` | Return both results in a checked product type, retaining both requests. |
| `persistText` | `E` | Lower a checked text computation to an immutable producer, not a host write. |
| `readBytes` | `E` | Describe raw file bytes, each a natural less than 256. |
| `persistBytes` | `E` | Produce a file from checked byte values, rejecting out-of-range values. |
| `#nix.publishImage` | `EEE` | Publish a closed image as a producer, checking argument arity and rejecting contextual arguments. |
| `#nix.workspace` | `EEEEEE` | Scope an operation callback and publish only a producer. No logical reduction or host IO during evaluation. |
| `utf8Bytes` | `E` | Encode plain text only; never discard context. |
| `decodeUtf8` | `E` | Validate octet range and UTF-8, returning Nothing on malformed input. |
| `readText` | `E` | Describe an unavailable UTF-8 artifact; never read it in evaluation. |
| `failBuild` | `IE` | Signal a failed computation, never inhabit its result type. |
| `Text` | `-` | Carrier for literal strings and opaque store references. |
| `#cmp.concat` | `E` | Join text without losing the identity of contextual parts. |
| `#cmp.hasPrefix` | `EE` | Inspect plain strings; Naktam derives equality and reserved-prefix policy. |
| `KnownMap` | `EE` | Carrier of host inputs with an element type and a possibly abstract manifest. |
| `#map.probe` | `IIEEEEE` | Observe an input binding or refute membership at the actual key. |
| `#map.replace` | `IIIPEE` | Replace existing bindings with a homogeneous product while retaining the manifest. |
| `#identity.Handle` | `E` | Opaque family over the checked producer and artifact kinds; no runtime operation or public constructor. |
| `#nix.node` | `IPEEEEEEE` | Construct a graph node with a homogeneous text product and checked environment keys. |
| `output` | `EE` | Select a named output of a producer, never a guessed concrete path. |
| `#nix.render` | `E` | Render an artifact as contextual text without dropping its dependencies. |
| `NativeImage` | `-` | Opaque representation of a compiled image. |
| `linuxX86_64` | `EE` | Pass the arity and a list of product routines with product tokens to the machine-code backend. |
| `imageChunks` | `E` | Expose the backend's image representation as transportable text chunks. |

Bootstrap rejects a primitive whose signature has sort `Prop`. Only checked,
sealed theorems can be used for erased global proof applications; hypotheses
come from the local telescope. This check excludes direct proof postulates,
not every inconsistent assumption: an arbitrary data-producing function
could still have an uninhabited result. The exact types and implementations
of these interfaces remain trusted. The sorts, equality rules, entry value
the `#inputs` marker, mixed input slots and computation rules are
not extra signature declarations; their obligations are described above and below.

### Trusted rules and execution dependencies

Kernel XXIV removed duplicate list dispatch and recursor position calculations,
not their underlying trust. The [replayed layout](../kernel/src/eliminate.rs) supplies both
handler ranges and the scrutinee offset, including any intervening indices.
Conversion still substitutes into constructor telescopes for indexed children;
execution still uses the fused child schedule. Neither is an oracle for the
other. The trust count remains four integer and two list shortcuts, plus the
literal representations and primitive reductions below.

| Area | What is trusted and why it remains |
| --- | --- |
| Sorts and functions | `Prop : Type`, `Type : #Kind`, the non-first-class status of `#Kind`, size checks, dependent products, binders, application, annotation, local scope and substitution establish the basic typing judgment. Let bindings use immediate lambda applications. |
| [Conversion](../kernel/src/normalize.rs) | Bounded unfolding, beta reduction, recursor computation, alpha equivalence and [representation reductions](../kernel/src/representation.rs) define which types are interchangeable. Both passes use these routines. A fuel limit is not a termination proof. |
| Inductives | The kernel's formation and elimination rules above are trusted, not the generator's output. [Index inversion and coverage](src/indices.rs) are elaboration only. |
| Equality | Typed `===`, reflexivity and the substitution rule above. `transport`, `rewrite` and `cast` are checked specializations. |
| Arithmetic, text and lists | The literal representation, compact optimizations above, `Text`, the scalar operations and their reductions. `+`, `-`, `*`, `quotient`, `divide`, `foldNat`, `foldList` and `listCons` are checked definitions. |
| Evidence | Ordinary typing and conversion check expanded terms. Search and expansion supply no judgments. |
| Known maps | `KnownMap` and the two host operations described above. Derivation-only inputs use `KnownMap Drv`; mixed inputs use checked product terms with exact symbolic slot wiring. |
| Build boundary | `#identity.Handle`, the input map and the node/output interface above. Recipe shapes, defaults and environment policy are Naktam code. The host preserves contextual text and validates concrete store attributes. |
| Native boundary | `NativeImage`, `linuxX86_64` and `imageChunks` give types to opaque host operations. The kernel does not establish machine-code correctness or sandbox behavior. |

The [evaluator](../eval/src/lib.rs), [native compiler](../native/src/lib.rs) and
[Nix backend](../nix/src/lib.rs) are additional execution dependencies. A
well-typed derivation is not a proof of what its external builder will do.

### Application spines

For the P10 change to the frozen `Term::App` argument field see the
[representation design](../../docs/SHARED-SPINES.md) and [formal review](../../docs/SHARED-SPINES-REVIEW.md).
The shared sequence is immutable across owners; callers using `App` directly
convert their argument `Vec` with `.into()`. Neither pointer identity nor a
prior reduction discharges a judgment. P9 closure comparison is confined to
elaboration; no closure, substitution environment or new rule is submitted.

The [head field](../../docs/SHARED-HEADS.md) is separately shared via
`Arc<Term<P>>`. Clone and consuming access preserve the tree at every
occurrence. Detach before writes, including binder renumbering. Substitution
can retain a constant or a local distinct from its target without retaining
any arguments. This does not make the head inert for conversion. See the
[formal review](../../docs/SHARED-HEADS-REVIEW.md).

A [negative occurrence summary](../../docs/SPINE-SUPPORT.md) is private
syntax metadata, not a claim from the elaborator. Only core computes it
from a complete scan of the current arguments, including shadowed locals.
A missing bucket permits retaining those arguments during substitution
and rules out a free occurrence. A possible hit still requires checking
binders. A separate bit records syntactic `Meta`, not certificates or
solutions. The head is always separate. Zero (cold or saturated) gives no
answer to either query. Every mutable borrow invalidates the summary. No
word is part of equality, serialization or the replay log format. See the
[storage review](../../docs/SPINE-SUPPORT-REVIEW.md) and [occurrence query
review](../../docs/OCCURRENCE-QUERIES-REVIEW.md).
