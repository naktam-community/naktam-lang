# What a `Verified` program guarantees

`verify` first elaborates the source, then [replays](src/kernel.rs) the resulting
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

The CLI, editor analysis, linked modules and bootstrap use a single checker.
`check --reduced` and `verify_reduced` remain aliases. There is no alternative
replay implementation, including in tests. The kernel rejects residual patterns,
recursive self-references and evidence slots. Even reflexivity must be an
explicit `#proof`, checked by conversion.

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
IDs and checked domains. A checked let computing a literal text list may
cache that result until the binder leaves scope. The temporary
candidate probe used by elaboration never supplies this environment.

The [export traversal](../core/src/term.rs) moves admitted definitions, entry and result type into
`Code` (`Term<Final>`). The three draft-only variants require an uninhabited
payload in this phase. Export rejects a residual even inside an annotation;
the evaluator has no runtime recovery path for such terms. Only final lambda
binders carry argument usage. The submission cannot supply it, and neither
typing nor conversion consults it.

Lowering and proof expansion are incomplete. Failure to construct an explicit
term is not evidence of an invalid source judgment.

## Declaration boundary

Replay checks the item sequence, not the frontend's name tables. It records
runtime definition order as each body is admitted, including the libraries
retained after bootstrap. A generated fold adapter lives in conversion only;
execution uses its checked fused layout. Sealed batches do not publish their
bodies. Replay rejects duplicate input keys and an entry application without
`main`. Both the evaluator and Nix backend use the exported key sequence,
not source metadata. `Verified::program` remains available for inspection.

Host and sealed batches stage their signatures before publishing any. The
kernel derives host erasure masks from the checked telescopes. An invalid
later declaration cannot publish a partial batch or an orphan mask.

Each signature must precede exactly one declaration in that batch. Definitions
cannot replace preceding globals, primitive operators or internal markers.
A program can repeat a bundled data declaration (for example `Option`),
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
occur as a local, so its result needs no substitution. Hidden products, list
types and concrete record types are exposed by bounded normalization when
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
actual divisor, and a record projection requires the actual selection.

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

Afterwards conversion and evaluation share [compact operations](../core/src/compact.rs)
on concrete inputs. Symbolic successor equations for `+`, `*` and `-` use the checked definitions;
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

### Schema evidence

Replay forms each field type of a submitted row at `Type` or `Prop`, never
`#Kind`. For inferred records, replay has already typed the values. It cannot
always re-infer their types' sorts from scratch: a reduced type family can
have a bare matching lambda at its head. The shared size test relies on
`#Kind` not being a legal function codomain. It inspects products recursively,
checks the admitted sort of a constant even if an alias outlasts the unfolding
budget, and treats residual lets as large. This test is conservative, including
for propositions quantified over large types.

The [schema library](src/schema.nk) defines `Missing` and `HasField` as
equalities of schemas. The private [selection operation](src/rows.nk) returns
an empty row or a singleton with the source field's type under a requested
destination label. The two predicates select a field under its own label. Selection
skips a known distinct extension, stops at a matching label and stays neutral
at unknown labels or schemas. A stuck selection does not imply absence.

Consequently a concrete field check is a reflexivity proof. A fact about an
abstract row remains applicable after extending it at another literal key
by conversion, not a separate evidence rule. Neither predicate has a rule
in proof search or replay. Insertion checks equality to the empty selection.

The kernel projects only from a concrete row. For an abstract row `s`,
`copy` returns a record indexed by the selection, without assuming the
field exists. If the selection is itself neutral, the elaborator supplies
the local equation to [narrow](src/row-policy.nk), which uses `transport`
to give that record a concrete singleton schema. Replay checks the equation
as an ordinary term. Concrete
selection and overlay share [one implementation](../core/src/compact.rs)
across schema types, record terms and runtime bindings. These operations and
selection through abstract unions are trusted; `narrow` is checked.

The only binary record operation in the [row interface](src/rows.nk) is a
right-biased overlay, returning a record indexed by right-biased schema
union. The [checked policy](src/row-policy.nk) derives disjoint `merge` with
an `All` proof over the patch's keys. `override` requires equality of the
union with the original schema and transports the overlay along that
equality. Contextual typing for patch literals and diagnostics remain in
the elaborator. Replay checks both wrappers as applications; neither has a
special kernel, conversion or evaluator rule.

`extend` is union with a singleton. `insert` overlays a relabeled singleton
into the base. The elaborator packages its operand as `{ value = x }`, so
the field can have either a small type or a proposition without conflating
their sorts. The checked `insert` signature requires the patch keys to be
exactly `["value"]` and the destination label to be absent. Its body copies
that field under the new label. No special relabeling primitive or rule for
enumerating keys at a symbolic label is needed. The evaluator reuses the
existing field binding rather than forcing an unused recipe.

## Inductive declarations

The [elaborator](src/inductive.rs) generates eliminators. The
[declaration rechecker](src/kernel/data.rs) does not call that generator.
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
witnesses and extension fields. It isolates the bound identity within each
lambda body and product range, not the domain. Each lambda records a byte
of unused-argument bits for itself and the next seven consecutive lambdas.
A non-lambda ends the prefix. Missing bits never authorize skipping work.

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

For a deeper call, a computational motive can return a finite record of
delayed results. The empty path means the current result. For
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

For [deep proofs](../../tests/proof-descent.nk), a record `T` of proofs is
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
families. Execution instead takes the payload of the fully applied private
rule without evaluating its other operands.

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
`xs` is concrete. The evaluator uses integer and sequence loops for the same
iterator and recursor layouts, and erases proposition-valued induction.
[Conversion and execution tests](../../tests/compact.nk) compare these
implementations on examples; the optimizations are not formally verified.

### Boolean comparison and text

The elaborator chooses a comparator from the synthesized operand type.
`Nat`, `Text`, `Bool`, `Option`, `List` and negation use [checked definitions](src/compare.nk).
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
against the admitted `pairs` definition with the shortcut disabled. Each case
must compute by conversion on rigid arguments. In particular, the cons/cons
case leaves the head test undecided and compares both branches, including the
recursive call on the two tails. Checking only constant callbacks would miss
an implementation that swaps the comparator arguments.

The fifth equation relates `sameLength` to `pairs` on two independent,
unknown lists. Bootstrap also applies the specialization's callback to two
fresh, distinct elements and requires it to compute `True`. No Rust code
matches a lambda shape to authorize skipping comparisons. Bootstrap checks
coverage and discards the temporary declarations. Only the joint success flag
passes through the replay snapshot to `Verified`; submissions cannot set it.
If the check fails, conversion and execution both use ordinary elimination.

For two compact lists, `sameLength` compares the stored lengths directly.
The [shared `pairs` loop](../core/src/compact.rs) always visits the common
prefix in order, propagating a mismatch, stuck test or error before deciding
by length. Partial applications and open lists unfold the admitted definitions.
Atomic `Nat` and `Text` literals need no reduction fuel.
Conversion gives only the outermost loop a small fixed allowance per position.
The fixed equations, their validation and both shortcuts remain trusted. Conversion
alone does not establish the order of effects in an alternative implementation.
[Lists.lean](../../formal/Naktam/Lists.lean) proves that the modeled loop agrees
with any worker satisfying the four equations, and justifies the length pass
and wrapper even with stuck comparisons. The cross-check compares Lean with
both optimized and ordinary replay. [Execution tests](../cli/tests/soundness.rs)
also compare an unoptimized copy, including errors from contextual text.

The remaining [scalar operations](src/scalars.nk) test a prefix and concatenate
a `List Text`. The text comparator takes the prefix test as an argument and
checks both directions: a proper prefix is not equality. The build policy
uses the same observation for its `__` rule. Interpolation is a concatenation.
Conversion only flattens literals. Execution preserves store references in
concatenation and rejects comparison of contextual text, even when a literal
part alone could decide the prefix test.

## Known maps and host erasure

The [map interface](src/maps.nk) assumes only `probe` and `replace`.
`probe` calls one of two supplied functions: the hit branch receives a
value of the element type; the miss branch gets a refutation of `Member`
at the actual key and manifest. The host must serve every promised key.
The refutation has no valid argument at runtime and is represented by
an erased value, not a constructor of the empty type.

The [checked adapters](src/map-policy.nk) choose the return type and both
branches. Static projection requires a membership proof, returns the value
on a hit, and eliminates the empty family `Void` on a miss by applying the
refutation to that proof. Dynamic lookup needs no proof; it constructs
`Some` or `None` itself. The evaluator has no separate rule for either
adapter. The kernel checks the adapter against the whole probe type, so
changing just the probed key invalidates an otherwise valid static read.

Replacement requires `Requires` for the patch's own keys and an
`All` proof that every replacement has the map's element type. The result
retains the original manifest. The elaborator selects the operation and
infers its arguments. Replay checks ordinary applications; neither record
projection nor the record overlay operation accepts a map. The host must supply
the actual inputs promised by the entry telescope and implement these
operations faithfully.

At bootstrap the checked host signatures determine which arguments are
implicit indices or evidence. The evaluator skips these positions before
evaluating their expressions, so an inferred manifest mentioning a recipe
does not register a derivation. This convention applies only to host calls,
not general implicit parameters, which can be used at runtime.

## Build boundary

The [elaborator](src/host.rs) indexes [checked adapters](src/build.nk) by
the exact field names of their input records. Only this private library
contributes entries. Ambiguous shapes fail bootstrap. Replay sees neither
the index nor a rule for selecting optional fields. Each adapter consumes
the original specification once, projects the fields, supplies defaults
and calls the host. The [environment policy](src/build-policy.nk) rejects
reserved names and the `__` prefix. There is no Rust list of reserved
attributes in the kernel.

The private [node operation](src/host.nk) requires two `All` proofs over keys
computed from `s`: each field must contain `Text`, and each key must satisfy
`allowed`. The caller cannot supply a different key list. Replay checks the
schema and both proofs even for a direct call that bypasses the adapter.
The host accepts the name, system, builder, argument list, `Record s` and
`Option Text` hash and `List Text` output names as typed operands, not a recipe record to decode. Private
operations compute [schema keys](src/rows.nk) and [text prefixes](src/scalars.nk)
during conversion; neither is a public function. `.out` on a
derivation renders `output d "out"` as contextual text. Rendering a `Store`
is one-way. Neither text nor a record can create a reference.

The kernel checks that primitive and host signatures are closed, well-formed
types. It assumes that the host implements them faithfully. It does not prove
that the policy rejects every attribute a particular Nix version may reserve,
that a builder is safe, or that a supplied hash matches downloaded bytes.

## Remaining trust inventory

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
[scalars](src/scalars.nk), [rows](src/rows.nk), [maps](src/maps.nk) and
[host](src/host.nk); the table is a regression check, not an input to replay.

| Primitive | Slots | Why the interface remains |
| --- | --- | --- |
| `Text` | `-` | Carrier for literal strings and opaque store references. |
| `#cmp.concat` | `E` | Join text without losing the identity of contextual parts. |
| `#cmp.hasPrefix` | `EE` | Inspect plain strings; Naktam derives equality and reserved-prefix policy. |
| `Schema` | `-` | Carrier for finite label-to-type rows with fields of either small sort. |
| `Record` | `E` | Type of a heterogeneous value indexed by its row. |
| `#row.schemaKeys` | `E` | Enumerate actual labels so a client cannot omit a field from a proof obligation. |
| `#row.select` | `EEE` | Obtain the empty or singleton schema for a dynamic label without resizing its field. |
| `#row.copy` | `IEEE` | Move the corresponding binding under a destination label without forcing its value. |
| `#row.union` | `EE` | Compute the result type of a right-biased overlay on heterogeneous rows. |
| `#row.overlay` | `IIEE` | Combine the corresponding bindings; disjointness and replacement policy are checked separately. |
| `KnownMap` | `EE` | Carrier of host inputs with an element type and a possibly abstract manifest. |
| `#map.probe` | `IIEEEEE` | Observe an input binding or refute membership at the actual key. |
| `#map.replace` | `IIIPPEE` | Update opaque map bindings from a typed record while retaining the manifest. |
| `Drv` | `-` | Opaque handle for a host input or a registered graph node. |
| `#nix.node` | `IPPEEEEEEE` | Register a graph node after checking the environment obligations. |
| `Store` | `-` | Opaque direct artifact or symbolic producer output. |
| `output` | `EE` | Select a named output of a Drv, never a guessed concrete path. |
| `#nix.render` | `E` | Render a Store as contextual text without dropping its dependencies. |
| `NativeImage` | `-` | Opaque representation of a compiled image. |
| `linuxX86_64` | `EE` | Pass the staged program and arity to the machine-code backend. |
| `imageChunks` | `E` | Expose the backend's image representation as transportable text chunks. |

Bootstrap rejects a primitive whose signature has sort `Prop`. Only checked,
sealed theorems can be used for erased global proof applications; hypotheses
come from the local telescope. This check excludes direct proof postulates,
not every inconsistent assumption: an arbitrary data-producing function
could still have an uninhabited result. The exact types and implementations
of these interfaces remain trusted. The sorts, equality rules, entry value
`#inputs` and computation rules are not extra signature declarations; their
separate obligations are described above and below.

### Trusted rules and execution dependencies

| Area | What is trusted and why it remains |
| --- | --- |
| Sorts and functions | `Prop : Type`, `Type : #Kind`, the non-first-class status of `#Kind`, size checks, dependent products, binders, application, annotation, local scope and substitution establish the basic typing judgment. Let bindings use immediate lambda applications. |
| [Conversion](src/normalize.rs) | Bounded unfolding, beta reduction, projection, recursor computation, alpha equivalence and the primitive reductions define which types are interchangeable. Both passes use these routines. A fuel limit is not a termination proof. |
| Inductives | The kernel's formation and elimination rules above are trusted, not the generator's output. [Index inversion and coverage](src/indices.rs) are elaboration only. |
| Equality | Typed `===`, reflexivity and the substitution rule above. `transport`, `rewrite` and `cast` are checked specializations. |
| Arithmetic, text and lists | The literal representation, compact optimizations above, `Text`, the scalar operations and their reductions. `+`, `-`, `*`, `quotient`, `divide`, `foldNat`, `foldList` and `listCons` are checked definitions. |
| Evidence | Ordinary typing and conversion check expanded terms. Search and expansion supply no judgments. |
| [Rows](src/records.rs) | `Schema`, `Record`, key enumeration, concrete projection, selection and field copying, schema union and record overlay. The language has no ordinary encoding yet for inferring arbitrary field types by label. |
| Known maps | `KnownMap` and the two host operations described above. Derivation-only inputs use `KnownMap Drv`; mixed inputs use exact record schemas checked again at replay. |
| Build boundary | `Drv`, the input map and the node/output interface above. Recipe shapes, defaults and environment policy are Naktam code. The host preserves contextual text and validates concrete store attributes. |
| Native boundary | `NativeImage`, `linuxX86_64` and `imageChunks` give types to opaque host operations. The kernel does not establish machine-code correctness or sandbox behavior. |

The [evaluator](../eval/src/lib.rs), [native compiler](../native/src/lib.rs) and
[Nix backend](../nix/src/lib.rs) are additional execution dependencies. A
well-typed derivation is not a proof of what its external builder will do.
