# What a `Verified` program guarantees

`verify` first elaborates the source, then [replays](src/kernel.rs) the resulting
[terms](../core/src/term.rs) in declaration order. Replay, not elaboration,
produces the definitions and runtime layouts used by the evaluator. This is a
second typing judgment, **not a machine-checked proof of kernel soundness** or
of equivalence between normalization, evaluation and the backends.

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

## Declaration boundary

Replay checks the item sequence, not the frontend's name tables. Each
signature must precede exactly one declaration in that batch. Definitions
cannot replace preceding globals, primitive operators or internal markers.
A program can repeat a bundled data declaration (for example `Option`),
but its family, constructors, handler order and eliminator layouts must
agree with those already admitted. Opaque interfaces and programs reserve
fresh binder identities from the terms themselves, not a supplied counter.
Replay opens local definitions and refinements with fresh identities, so they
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

[Search](src/evidence.rs) proposes a [derivation](src/proof.rs). A
`Certificate` term references one derivation by ID. The ID does not identify
a proposition, and arbitrary applications cannot carry side conditions.
For each use, replay reconstructs the
expected proposition from the types and operands, then checks the proposed
rule. For example:

- For `p.cc`, where `p : KnownMap Drv ks`, the goal is `Member "cc" ks`.
  Search submits applications of `here` and `there` using positions in the
  **actual** list. A wrong position cannot prove an unrelated key.
- An equality certificate gives a directed tree of hypotheses, reflexivity
  and substitutions. Replay synthesizes its conclusion from the leaves, then checks
  that conclusion against the goal. A local equation never becomes a conversion
  rule, and replay never chooses which way to orient it.
- For `x / y`, the goal is `y > 0`. A positive product needs two proofs; a
  positive sum needs a proof for the indicated summand. For an abstract
  record projection the cited equation must concern the actual selection.

Slots index the local telescope, not names or elaborator-assigned binder IDs.
The kernel starts without the theorem index or equality templates, including
when rechecking a bundled library.
There is no fallback to search for a damaged certificate. A bare
internal `#proof` can establish only reflexive equality by conversion.
Conversion and evaluation erase the certificate ID; the proof table is discarded
after replay. [Mutation tests](src/kernel/tests.rs) corrupt certificates even
when a valid proof of the same goal exists.

### Sealed theorem applications

An `Apply` certificate names a sealed proof, selects the arguments of the
goal or one of its operands, and supplies a derivation for each remaining
premise. For `(x * y) > 0`, the product theorem takes the arguments of
operand zero, namely `x` and `y`. Replay obtains their types from the
checked signature of `*`, not from the certificate. It checks each theorem
domain, rules out dependencies on erased premises, and checks the conclusion
against the entire goal. Only proofs checked at sort `Prop` during sealing
are eligible, never arbitrary globals or the declaration under review.

Search indexes these theorems by their conclusions, looking for leading
parameters in order in `P x y` or `P (f x y) z`. This is a heuristic, not a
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

Search chooses `empty` and `prepend` to build `All`, or `tail` and `head`
to project a fact. Replay knows neither predicate nor any of these lemmas by
name. A `Chain` certificate describes runs of sealed theorem applications,
starting at the goal or a local hypothesis. Replay inverts the checked
signature of the source to recover the types of its parameters and final
list argument. The certificate can select parameters, elements and suffixes,
never supply values or their types. Each step checks the theorem domains,
including any element proof and the previous conclusion, before comparing
the final conclusion to the goal. Repetition keeps the certificate compact;
replay still materializes list suffixes. Explicit local facts are recognized
by equality formation or a saturated signature returning `Prop`, not a list
of predicate names.

### Natural order

The four infix relations are [sealed predicates](src/order.nk) of type
`Nat -> Nat -> Prop`. Strict order matches on the truncated difference:
zero gives falsity and a successor gives a reflexive equality. Non-strict
order requires a zero difference in the opposite direction. The `>` and `>=`
introductions take the operands and one equality proof. For `5 > 2` that
equality is `NatSucc ((5 - 2) - 1) === 5 - 2`. Search tries reflexivity
and replay checks it again by conversion. There is no predecessor or
comparison result in the certificate. The `<` and `<=` theorems take proofs
of `>` and `>=` at swapped operands. Thus `0 < x * y` can reuse the same
proof of positivity as division, including local premises. Proof search
only tries these conversions in one direction. Separate theorems weaken
strict comparisons to non-strict comparisons by recursion on the operands,
and turn equality into non-strict order by substitution. These are Naktam
proofs, not properties assumed by the search algorithm.

### Natural arithmetic

[Addition, multiplication and truncated subtraction](src/naturals.nk) and
the [quotient worker](src/arithmetic.nk) are structurally recursive Naktam
definitions. [Bootstrap](src/arithmetic.rs) checks
them before using compact arithmetic, including before interpreting `x + 1`
as a successor or cancelling offsets in index inversion. `NatZero` and
`NatSucc` on concrete literals still use the literal representation.

For each operator the checker verifies the numeric inputs and result and tests its
defining reductions at rigid variables. For example, multiplying `x` by
`NatSucc y` must reduce to `x * y + x` without a Rust multiplication rule.
For subtraction it checks `0 - y`, `NatSucc x - 0` and the two-successor
case independently of the symbolic laws. Dropping a proof can remove a
rewrite but cannot weaken the checks that justify literal computation.
[Four checked proofs](src/natural-laws.nk) supply the other directions:
`0 + x`, `0 * x`, `x - 0` and `x - x`. Bootstrap compiles their checked
statements, not their names, into a private table. Only a binary arithmetic
operation on `(0, x)`, `(x, 0)` or `(x, x)` can contract, and only to zero
or the matched natural `x`. The same matcher reads the theorem and selects
an operand during conversion. Other shapes stop bootstrap. No rule is active
while checking the library; user proofs cannot extend the table. The proof
bodies are not exported.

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
as an ordinary term, not a reference into the certificate table. Concrete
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

The kernel then consumes each proposed signature one binder at a time.
`fold` replaces every child with a result. `rec` and `induct` keep the
original fields and append a hypothesis at each child's own indices; their
motives return `Type` and `Prop` respectively. The branch must conclude at
the actual constructor applied to those fields. The final binder is the
scrutinee, and the conclusion must use that same scrutinee.
During reduction of an indexed recursor, each field is substituted while
later fields are still bound. This keeps an earlier argument free even if
its identity coincides with a later field of the constructor.

The checker compares the opened parts of the proposed signature directly
against this rule. It does not normalize an unverified proposal (which could
erase a bogus ascription) or run evidence search on normalized indices (whose
original certificates were checked in the constructor's scope). This validates the
generated signatures, not the metatheory of the elimination rule itself.

### Matching and coverage

The [index rules](src/indices.rs) are shared by both passes. They can read
types and allocate fresh identities, but do not call the elaborator's
[unifier](src/infer/unify.rs). Only fresh hidden fields and representatives
of refinable indices can be assigned. Repeated occurrences share a single
representative, and every assignment must point backwards in scope.
Inversion descends through injective heads and cancels known additive
offsets, not subtraction or arbitrary function applications.

Inversion returns a single ordered list of explicit fields, fresh hidden
binders and forced arguments. Only explicit fields consume source patterns.
Replay walks the submitted slots against the checked constructor telescope,
substitutes actual fields in order and checks the resulting indices against
the branch domain. It requires exactly one hidden marker per implicit field:
`#index` binds an existential; `_` skips a forced argument.

A small datatype may package a type with a value. A constructor branch
binding such a large field must have a small result. Otherwise matching
`Pack : Type -> Box` could define `decode : Box -> Type` with
`decode (Pack a)` reducing to `a`, even for `a = Box`. Replay checks all
new bindings, including hidden existentials and nested patterns. Forced
indices are already determined and introduce no binder. The rule uses the
conservative size test described above. Generated folds and recursors
already require their results at `Type` or `Prop`, not `#Kind`.

Both passes check coverage on the **executable** patterns, including those
hidden positions. A hidden marker cannot discriminate between alternatives.
There is no second tree with hidden fields stripped out. Coverage excludes
only proved clashes. If inversion fails, the constructor remains a coverage
obligation and no partial substitution is used to prune nested branches.
The matrix check rejects on budget exhaustion. [Nested examples](../../tests/coverage.nk)
exercise mixed hidden positions, dependent children and wildcards.

The structural check follows these same constructor slots through the
checked pattern, consuming branch lambdas in binding order. A recursive
call must supply a bound variable reached exclusively through one or more
direct child slots. A catch-all binds the whole scrutinee, and an ordinary
field is not a child even if later refinement gives it the recursive type.
This is still a trusted syntactic decrease check, not a termination proof
for the full language.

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

[The equality library](src/equality.nk) and the arithmetic and order proofs import `subst`. The core
rule checks a carrier `A` (a small type or `Type` itself), `x, y : A`, a
sort `S` (`Type` or `Prop`), `P : A -> S`, a witness of `x === y` and a
payload of type `P x`. The result has type `P y`. Conversion reduces this
application only at definitionally equal endpoints, even for constant
families. The evaluator recognizes a checked wrapper returning its last
argument through substitution and skips the erased prefix, including when
partially applied. The public function names have no operational rules.

For automatic evidence, bootstrap opens the checked [symmetry and transitivity
proofs](src/lemmas.nk) on distinct symbolic arguments. This exposes the
substitution, motive and premises without reducing the substitution away.
Only search interprets these templates. It submits `Subst` nodes naming
which endpoint varies and supplying a witness and a payload. There are no
certificate rules for symmetry or transitivity. Replay derives the carrier
and direction from the witness and the fixed endpoint from the payload
(the starting point for reflexivity). It reconstructs an equality motive
at sort `Prop` and checks both premises against the same substitution
telescope as `#subst`. Even if two compact literals look identical, their
carriers must agree. Marker names never enter replay or the user context.

This restricted erased use of substitution can also relate proofs, types or
large families. Their carrier comes from the checked hypotheses. Replay does
not apply `{a : Type}` to a proposition or large type, or expose an operation
for transporting runtime data at those sorts. Inversion and specialization
of this fragment are trusted, not a new universe-polymorphism principle.

## Literal representation

The [initial data declarations](src/data.nk) use only the two sorts. They
pass through both checks before the primitive signatures are installed.
`check_host_layouts` then verifies that the declared constructors, order and
types agree with the assumptions of literal storage, comparison and optional hashes.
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

The checked `list` wrapper first calls `pairs` with `x => y => True` to
test length alone. Only equal lengths need the actual element comparator.
This ordering matters for neutral comparisons and contextual text. It is
part of the library, not an extra conversion rule for unequal lengths.

For literal lists, conversion and evaluation recognize the recursive `pairs`
body and use a [shared loop](../core/src/compact.rs). The exact constant-true
callback allows a direct length check. Otherwise the loop must visit the
common prefix in order, propagating a mismatch, stuck test or error before
deciding by length. A changed body falls back to ordinary recursion. Atomic
`Nat` and `Text` literals need no reduction fuel. Conversion gives only the
outermost loop a small fixed allowance per position for ordinary computation.
The recognizer and shortcut are trusted. Tests compare the loop with an
unoptimized copy, not just with the other consumer of the same loop.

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
`Option Text` hash as typed operands, not a recipe record to decode. Private
operations compute [schema keys](src/rows.nk) and [text prefixes](src/scalars.nk)
during conversion; neither is a public function. `.out` on a
derivation elaborates to the private output operation.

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
| `#nix.node` | `IPPEEEEEE` | Register a graph node after checking the environment obligations. |
| `#nix.output` | `E` | Introduce a contextual output reference, not a guessed store path. |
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
| [Conversion](src/normalize.rs) | Bounded unfolding, beta reduction, projection, pattern and recursor computation, alpha equivalence and the primitive reductions define which types are interchangeable. Both passes use these routines. A fuel limit is not a termination proof. |
| Inductives | The kernel's formation and elimination rules above are trusted, not the generator's output. Index inversion, coverage and [structural decrease](src/inductive.rs) still use shared rules. |
| Equality | Typed `===`, reflexivity and the substitution rule above. `transport`, `rewrite` and `cast` are checked specializations. |
| Arithmetic, text and lists | The literal representation, compact optimizations above, `Text`, the scalar operations and their reductions. `+`, `-`, `*`, `quotient`, `divide`, `foldNat`, `foldList` and `listCons` are checked definitions. |
| [Evidence rules](src/proof.rs) | Reflexivity, assumptions, compact theorem application and erased substitution as described above. Rule validation is trusted; which proofs the elaborator tries is not. |
| [Rows](src/records.rs) | `Schema`, `Record`, key enumeration, concrete projection, selection and field copying, schema union and record overlay. The language has no ordinary encoding yet for inferring arbitrary field types by label. |
| Known maps | `KnownMap` and the two host operations described above. The host supplies only `KnownMap Drv` at entry. |
| Build boundary | `Drv`, the input map and the node/output interface above. Recipe shapes, defaults and environment policy are Naktam code. The host preserves contextual text and validates concrete store attributes. |
| Native boundary | `NativeImage`, `linuxX86_64` and `imageChunks` give types to opaque host operations. The kernel does not establish machine-code correctness or sandbox behavior. |

The [evaluator](../eval/src/lib.rs), [native compiler](../native/src/lib.rs) and
[Nix backend](../nix/src/lib.rs) are additional execution dependencies. A
well-typed derivation is not a proof of what its external builder will do.
