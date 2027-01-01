# Demand during conversion

For a different question — how much checking a library consumer needs —
see the [declaration census](#declaration-census).

## Reproducer and design

Checking an argument and computing its value are different obligations.
For `skip : Nat -> Nat` defined by `skip = x => 4`, replay failed to
establish this equality with the previous reduction schedule:

```haskell
twice : (Nat -> Nat) -> Nat -> Nat
twice = f => x => f (f x)
skip : Nat -> Nat
skip = x => 4
p : skip ((foldNat ((x : Nat) => x) (i => twice) 12) 4) === 4
p = Refl
```

The expression itself type-checks. Under `skip`, conversion reduced it
before exposing the function. Each `twice` substitutes the preceding
function twice into a lambda body. Even before applying that function to
`4`, its expanded syntax can grow exponentially. The exhausted evaluator
could leave the application of `skip` stuck instead of obtaining `4`.
Replacing `skip` with the identity demands the work; that control should
not get a cheaper equality by ignoring its operand.

The narrow change is to **inspect**, not reduce, the function first. Look
through consecutive lambdas visible directly or one annotation, transparent
definition or let away. A body containing inference variables may acquire
a use through a solution. If the body is meta-free and the binder is absent,
resolve metas in the corresponding argument but do not compute it. Keep
that argument in the spine. Apply the existing capture-avoiding substitution
and charge beta steps as before. Other arguments still reduce before the
head. Compact operations do not expose their definitions for this probe.
This is not general weak-head normalization. It does not change runtime
argument order, build sequencing, erasure or the type-checking rules.

## Formal review

The [replay inventory](../crates/kernel/AUDIT.md) and [trust boundary](../crates/verify/TRUST.md)
require checking *every* application argument before using the dependent
result. No inference or checking path may use non-occurrence to skip that
check. Only the reduction schedule changes. In the [Lean model](../formal/Naktam/Reduction.lean),
`Red.beta` permits substitution of an unreduced argument. Even a mistaken
prediction of non-use must not produce a dummy value or an equality: the
original argument is passed to substitution, or retained in the residual
if fuel runs out. The model covers beta, not the Rust occurrence traversal,
resource limits, or elaborator solutions. No new rule or budget is needed.

- [Kernel tests](../crates/kernel/src/normalize.rs) check both sides of a
  projection, including the exact residual before the last beta step. A
  literal-list cache records whether a discarded global actually unfolded.
- [Replay tests](../crates/verify/src/kernel/tests.rs) mutate the operand of
  the proof above to `False`. Replay must reject it at the `Nat` domain,
  even though reduction could discard that argument.
- [Rust/Lean comparisons](../crates/verify/src/kernel/crosscheck.rs) cover
  correct and incorrect equations for a constant function applied to a
  reducible argument, with and without a malformed inner annotation.

## Measurements and remaining limit

```sh
for case in type linear discard demand; do
  cargo xtask conversion-demand "$case" --depth 14 --cli target/release/naktam
done
```

The [probe](../crates/xtask/src/bench/mod.rs) runs only `check --reduced`,
not `eval`. Each process has a 256 MiB address-space limit and an eight-second
timeout. Depth is capped at 14. The probe reports an unproved equation
separately from a crash, timeout or other error. The Rust regression, not
a timing threshold, requires the discarded case to pass.

Local Linux release builds, three fresh processes per cell, depth 14.
CPU seconds are medians; RSS is the maximum child high-water mark in MiB,
including process startup. The before build already has the `List Text`
manifest fix. Failed runs include constructing the error diagnostic.

| What is checked | Before: CPU / RSS | After: CPU / RSS | Decision |
|---|---:|---:|---|
| `type`: infer the fold's result type only | 0.071 / 19.4 | 0.072 / 19.5 | Both checked |
| `linear`: demand `f x` instead of `f (f x)` | 0.072 / 19.5 | 0.072 / 19.5 | Both checked |
| `discard`: constant function ignores the fold | 0.324 / 37.8 | 0.073 / 19.4 | Unproved → checked |
| `demand`: identity function returns the fold | 0.319 / 37.7 | 0.325 / 37.8 | Both unproved |

An intermediate experiment **reducing** the head first solved `discard`,
but raised peak RSS on `demand` to 43.6 MiB. The final implementation
preserves the original order for used arguments, including at exhaustion.
At depth 8, all cases passed on both builds. At depth 12 the discarded
proof already failed on the old build and passes on the new one.

The two problems are separable. Conversion can avoid expanding a discarded
argument. For a demanded argument, using `f` twice changes both the size of
the substituted term and the number of beta steps. These measurements do
not apportion the cost between them. Sharing syntax could reduce allocation
without making `2^n` applications fit a fixed reduction budget.

This is not a general speedup. On successful inputs, three alternating
trials of [check-speed](../crates/xtask/src/bench/mod.rs) with `--reduced` gave
median wall times of 0.075 → 0.075 s for `tests/transport.nk`, 0.891 →
0.908 s for Mathlib's `Algebra/RationalRing.nk`, and 1.058 → 1.084 s for
`naktam-pkgs/main.nk`. The occurrence probe itself has a cost. These small
samples do not separate that overhead from timing variation.

## Can closures share a demanded function?

The [test-only prototype](../crates/verify/src/kernel/closures.rs) takes
its inputs from `Kernel::recheck_library`, not an unverified proposal. It
uses the actual `foldNat` definition, a bounded `recNat` loop and strict
arguments. The first experiment applies closed functions to natural numbers;
the second compares functions and dependent types in a small fragment. The
prototype cannot check types or submit proofs. Neither `check` nor `eval`
calls it.

```sh
nix develop --offline -c cargo test --locked --release -j1 -p naktam-verify \
  --lib kernel::closures -- --nocapture --test-threads=1
```

A lambda borrows its body and captures an immutable chain of bindings.
Looking up the same function twice shares one closure. To inspect a result
as syntax, the experiment writes each needed capture as an ordinary local
binding rather than substituting copies into every use. For example, a
single level of `twice` reads back like this:

```haskell
{
  f : Nat -> Nat = x => x;
  (x : Nat) => f (f x)
}
```

This also avoids nesting copies of the same binder ID along a single path,
which would be invalid in a fresh submission. The capture's value is outside
its binder. Readback only handles the fixture's `Nat` and `Nat -> Nat`
captures; this is not a general algorithm for dependent types.

### Depth 14, applied to 4

| Step and initial function | Kernel tree nodes | Let nodes¹ | Plain calls | Cached calls | Answer |
|---|---:|---:|---:|---:|---:|
| `f x`, identity | 44 | 142 | 15 | 15 | 4 |
| `f (f x)`, identity | 98,300 | 170 | 32,767 | 15 | 4 |
| `f (f x)`, successor | 131,068 | 172 | 32,767 | 32,767 | 16,388 |

¹ Both size columns count **all** core term nodes before the final application,
not bytes, allocation traffic or peak RSS. The let form includes annotations.
A single-use function is cheaper as a tree here. In the repeated cases the
compact syntax would still expand if passed straight back to `nf`.

Calls count lambda bodies entered **after** constructing the function.
Each entry allocates one binding. Setup took another 31 entries in every
row. Each function retained 14 bindings, and the uncached runs peaked at
29 live bindings. The same computation can therefore require little live
space but still allocate many short-lived bindings. These counters are not
the kernel's fuel model or a production speed comparison.

In this experiment the optional cache holds just the last completed `Nat`
input and `Nat` output on each closure. Identity repeatedly calls the same
closure with `4`, giving 14 hits. Successor changes the input each time,
giving none.
The tests distinguish two closures with the same code but different captures
and reject a retry of an incomplete call after a 4,096-entry budget runs out.

The experiment compares all three families at depths 0, 1, 4, 8, 12 and 14.
It checks that the compact term is closed, checks it against `Nat -> Nat`
with the kernel, and compares its expansion with that of the original fold.
It compares applied results with kernel literals through depth 8. At higher
depths it checks the mathematical result independently; it does **not**
assume that exhausting kernel fuel proves anything. As a separate depth-14
control, ordinary `naktam eval` returned `[4, 4, 16388]`.

## Comparing closures without rebuilding trees

The [direct comparison probe](../crates/verify/src/kernel/closures/compare.rs)
opens two lambdas with the **same fresh variable**, not a sample number.
It compares product modes and domains before opening both ranges this way.
A blocked application retains its head and every argument. For `recNat`
this includes the motive, both handlers, the unknown input and any arguments
applied to its result. There is no eta expansion. A run of successors over
an unknown input uses a count and a shared base, not nested syntax.

The cache also accepts a bare fresh variable as input or output. Its token
is distinct from a number or source binder ID and isn't recycled when the
comparison leaves a binder. An application headed by that variable isn't
the variable itself and cannot use its cache entry.

For small examples the kernel checks that each equality is well formed,
then tries `#proof`. The tests require agreement with independently assigned
equivalence classes and both cache settings. This covers 227 ordered pairs
for functions, captures, dependent products and propositions, plus 40 for
blocked recursors. Negative examples include selecting different binders
with the same printed name and changing only a trailing argument.

### Depth 14, compared with identity

| Initial function under `f (f x)` | Plain entries | Cached entries | Hits | Comparison |
|---|---:|---:|---:|---|
| Identity | 32,799 | 47 | 14 | Equal |
| Successor | 32,799 | 32,799 | 0 | Unequal |

Unlike the applied table, these counts include 31 setup entries and one
entry for the other side. All four runs peak at 29 live bindings.
Both comparisons visit just two pairs of values:
the functions and their results. Most work happens when opening the bodies.
The kernel checks the endpoints' types, **not** the deep equalities. The
probe neither reads back syntax nor calls the kernel normalizer to compare.

With a 4,096-entry cap, only the cached identity fold finishes. It also
rejects `x => 4`, despite agreeing at `4`. The other runs report exhaustion,
not inequality. The probe separately limits comparison to 4,096 pairs and
depth 96. Exceeding either limit or encountering unsupported recursion
also yields no decision. These limits aren't kernel fuel: for example,
unfolding a definition doesn't count as a lambda entry here.

Strict arguments alone don't explain the repeated work. Sharing the function
keeps the environment small; caching saves work only when calls repeat.

## Can a shared work budget reproduce replay?

The [work experiment](../crates/verify/src/kernel/closures/work.rs) separates
two questions: how much work did the machine perform, and how much work
should a comparison be allowed to do? It counts one visit for each term
evaluated (including an unfolded body), binding inspected, application,
`recNat` iteration and pair of values compared. Both operands, the bodies
opened during comparison and all recursive calls use **one** budget. This
counts machine events, not bytes or CPU instructions. A separate evaluation
depth guard stops long chains of annotations even if no lambda is entered.

A completed cache entry records the logical cost of its body, including
costs charged by nested hits. A hit still visits the application and must
pay the entire saved body cost before returning its result. This lets the
cache reduce actual visits without changing the work threshold. For example,
after evaluating the identity lambda once, applying it twice costs seven
units (one lambda, two applications, two locals, two binding inspections).
With a hit it performs five visits. Six units still give **no decision**.

For all 267 small equations, the tests use the uncached cost as a reference.
With and without caching they require the expected answer at that cost and
exhaustion at zero, half and one unit short. The separate beta, comparison
and depth guards do not bind in this test. This is a fixture result, not a
general equivalence between machines with different resource limits.

### A counterexample to tuning the threshold

The following goals compare `take (fold 4)` or `skip (fold 4)` with `4`,
where `fold` is the repeated identity function from the reproducer. `take`
returns its argument; `skip` returns `4`. The kernel checks the goal and
tries `#proof` independently. Both strict runs finish with `true` under the
large experimental budget. The last column instead caps logical work at
4,096 units, with the same outcome for both cache settings.

| Function | Depth | Kernel proof | Logical work (uncached visits) | Cached visits | Capped comparison |
|---|---:|---|---:|---:|---|
| `take` | 8 | Checked | 3,655 | 181 | Equal |
| `skip` | 8 | Checked | 3,654 | 180 | Equal |
| `take` | 12 | Unproved | 57,439 | 253 | Exhausted |
| `skip` | 12 | Checked | 57,438 | 252 | Exhausted |
| `skip` | 14 | Checked | 229,482 | 288 | Exhausted |

**No single threshold on either count matches replay.** Any threshold high
enough for `skip` at depth 14 also admits `take` at depth 12. Replay avoids
computing the discarded operand, while this machine is strict. Moreover,
[kernel conversion](../crates/kernel/src/normalize.rs) can compare residual
syntax and uses separate normalization and comparison passes, not this
single meter. An unproved goal isn't evidence of inequality.

## What keeps a small result alive?

The [ownership probe](../crates/verify/src/kernel/closures/memory.rs) still
evaluates arguments strictly. Before experimenting with thunks, we need to
distinguish three numbers:

- **Retained:** bytes reachable while holding just the returned value.
- **Peak live:** the most bytes held simultaneously, including temporaries.
- **Cumulative:** all bytes allocated, even if released immediately.

The experiment builds a block with `n` independent bindings of `repeat14`
and returns `x => x`. Replay checks the block at `Nat -> Nat`. A closure
that saves the whole scope keeps all `n` bindings plus 14 bindings inside
each folded function. This is a retention problem even without thunks or
cycles: a tracing collector could not reclaim reachable bindings either.

The probe now omits the scope when a lambda body or product range is just a
literal, global or its own parameter. This constant-time check doesn't walk
an unmetered syntax tree. An outer local still needs its environment, and
compound bodies still capture the full scope. This isn't general free-variable
analysis.

| Bindings in block | Retained bindings before → after | Retained bytes before → after | Peak live bytes, both | Cumulative bytes, both |
|---:|---:|---:|---:|---:|
| 0 | 0 → 0 | 112 → 112 | 112 | 112 |
| 1 | 15 → 0 | 3,112 → 112 | 3,952 | 7,384 |
| 8 | 120 → 0 | 24,112 → 112 | 25,736 | 58,288 |
| 32 | 480 → 0 | 96,112 → 112 | 100,424 | 232,816 |

Trimming fixes retention here, **not the peak**. The entire block is still
constructed. Cloning the returned handle doesn't allocate a second graph;
dropping the last one releases the graph. Another test runs 1,024 independent
comparisons, checking that each ledger reaches zero live bytes and a weak
reference to it expires after the session ends.

### Why bound both live and cumulative allocation?

The depth-14 comparisons against identity show the opposite pattern: short-lived
bindings can be cheap to keep alive but expensive to construct repeatedly.

| Fold | Cache | Peak live bytes | Cumulative bytes |
|---|---|---:|---:|
| Repeated identity | Off | 4,344 | 2,890,768 |
| Repeated identity | On | 4,344 | 8,592 |
| Repeated successor | Either | 4,408 | 2,890,832 |

This is why the first ownership experiment uses reference counting instead of
an arena that keeps every allocation until comparison ends. With no reuse,
such an arena would retain even the dead temporaries. The reference graph
only points to older nodes, and a cache entry holds atoms and a cost, never
an owning edge back into the graph. A mutable thunk storing its result would
need a fresh review of that invariant.

The prototype checks **256 KiB live and 16 MiB cumulative per experiment**
before allocating a semantic node or argument buffer. The tables model the
64-bit Rust layout of nodes, two reference-count words and requested backing
storage for argument vectors. They exclude the fixed ledger, allocator
overhead, stack, borrowed checked syntax, readback and kernel replay. These
are not RSS limits. Extending an argument vector charges the replacement
while the old buffer is still live. Only the live charge is refunded on drop.

For each of the 267 small equations and the two depth-14 comparisons, tests
measure limits separately with and without caching. An exact fit must give
the same decision. For allocating cases, reducing either limit by one byte
must give a distinct resource error, never an equality or inequality. The
tests check for zero live bytes on both success and failure.

## Sharing a suspended argument during conversion

The [demand experiment](../crates/verify/src/kernel/closures/demand.rs)
varies how a lambda receives an operand. The earlier call-result cache is
**off** in every column. Sharing the result of evaluating `f` is not the same
as caching the result of applying `f` to a particular argument.

- `Strict` evaluates the operand before entering the body.
- `Leaf` delays it only if the body is a literal, a global or a different
  local. This constant-time control is narrower than the kernel's actual
  non-occurrence check. It does not scan arbitrary lambda bodies.
- `Name` evaluates a suspended operand in the caller's environment on each
  lookup. `Need` does this once, replacing the suspension with the completed
  value. Both still use evaluated arguments for neutral spines, the bounded
  recursor and rigid variables supplied by the comparison machine.

Run the `kernel::closures` tests above with `--nocapture`. The table shows
physical visits during a comparison, **not** kernel steps or elapsed time.
`linear14` folds `once` over identity. `repeatN` folds `twice` over identity.
The operands here reference replayed globals, adding two visits compared
with the inlined demand probe above. All measurements below are test-only.

| Compare with the expected result | Strict | Leaf | Name | Need | Kernel proof |
|---|---:|---:|---:|---:|---|
| `skip (repeat14 4)` vs `4` | 229,484 | 7 | 7 | 7 | Checked |
| Bind `linear14 4` once, use it twice in an equality | 238 | 238 | 447 | 236 | Checked |
| `twice linear14 4` vs `4` | 331 | 331 | 437 | 329 | Checked |
| `take (repeat8 4)` vs `4` | 3,657 | 3,657 | Depth limit | Depth limit | Checked |
| `take (repeat12 4)` vs `4` | 57,441 | 57,441 | Depth limit | Depth limit | Unproved |

For the duplicate value, `Need` avoids the second evaluation but still pays
447 logical visits, the `Name` cost. For the function it pays 437. A hit
also accounts for the saved beta entries and maximum relative evaluation
depth at the **current** lookup site. Only actual allocations count against
the byte limits. A failed force does not publish a value. The regression
retries after exhaustion, then independently tests insufficient work, beta
and depth budgets on a hit. The 267 small equations also check all three
new policies against independent kernel judgments and exact heap limits;
`Name` and `Need` agree at, and fail one unit below, the measured work cost.

On the demanded depth-8 fold, strict evaluation reaches depth 19. Both
delayed strategies reach 96 **before a single hit**. Sharing completed
results cannot shorten the first chain of outstanding lookups. `Leaf`
finishes the depth-8 case under 4,096 logical visits and runs out of work
at depth 12. This matches these examples only. With a larger budget the
machine finishes both, whereas the kernel still cannot prove the latter.
Exhaustion is not inequality. In a separate negative control `skip False`
computes to `4` in the delayed machines but fails kernel type checking.
The probe never authorizes a proof, skips replay or changes runtime demand.

### What a suspension retains

The nonrecursive operand is outside the new binding. It saves the caller's
scope **before** that binding exists. Forcing consults only that scope and
the replayed library, not the scope of the lookup. A cached result can own
new closures, but those closures can only capture values built from the
earlier environment, not the cell being filled. This argument depends on
the absence of recursive bindings and arbitrary mutable references. A test
lets two closures escape with identical operand syntax and different caller
locals, then alternates calls to make stale sharing visible.

Construct 32 independent bindings of `repeat14` and return `keep (take 7)`.
Hold the returned function while applying it twice. Measured bytes use the
same modeled heap as above; all charges reach zero after the last drop.

| Strategy | Retained before calls | Retained after calls | Peak | Cumulative |
|---|---:|---:|---:|---:|
| Strict or Leaf | 200 | 200 | 100,424 | 233,392 |
| Name, no trimming | 6,184 | 6,184 | 9,880 | 10,648 |
| Need, no trimming | 6,184 | 296 | 9,880 | 10,352 |
| Name, trimmed | 296 | 296 | 9,880 | 10,648 |
| Need, trimmed | 296 | 296 | 9,880 | 10,352 |

`Need` can release the saved scope after a successful force. Trimming can
avoid retaining it even when the result is never applied. The bounded
lookahead recognizes a constant or number, or an application with at most
four operands whose head and operands are all such leaves. An actual local
in the head or any argument still requires the caller. These savings are
about **reachability**, not garbage collection. Nor are suspensions always
cheaper: for `twice linear14 4`, `Need` peaks at 8,912 bytes versus 4,520
for `Strict`. These results favor selective demand over blanket suspension
for this fragment, not a language-wide change of evaluation strategy.

### Logical depth versus pending work

The [explicit-stack experiment](../crates/verify/src/kernel/closures/stack.rs)
runs the same four strategies without recursive calls to evaluate, apply,
force or compare. A tail transition still counts toward logical depth but
doesn't need a return frame. With the original depth limit of 96, both
engines stop at the same point on `take (repeat8 4)`. The depth failure
is a policy decision, not evidence that the Rust stack was full.

`Need` normally leaves a frame to save each successful result. As a fifth
control, release the lookup scope and ask whether the pending update holds
the **only** strong reference to the cell. If so, restore the enclosing
depth meter immediately and evaluate the operand without saving the result.
No later lookup can observe that write. Counting references to the cell
*before* releasing the scope would be misleading: many closures can share
one binding, with just one reference from that binding to the cell. The
test for a shared scope fails at two different frame limits, retries, then
requires a hit. The duplicate-operand equation still gets its hit too.

The `kernel::closures` command above runs both machines on the 267 equations
and compares answers, logical work, visits, depth, beta steps, compared
pairs, rigid tokens, forces and hits. One unit short of the measured work,
each must stop, not report inequality. The eight-round fold also tests
exact and one-short budgets independently for pending frames, depth, work,
beta steps, peak bytes and total bytes. Both successful and failed runs
must release all frames, bindings and modeled heap charges.

The diagnostic runs below raise **only the experimental logical depth**
to 65,537. The 1,000,000 visits, 40,000 beta steps, byte limits and 2,048
evaluation frames still apply. At an intermediate depth limit of 2,048,
all the delayed variants finish round 8 but hit depth at rounds 12 and 14.
Each cell below gives peak **occupied frames / live semantic bytes** for
`take (repeatN 4)`; `stop` means the next allocation would exceed 256 KiB.

| Rounds | Strict or Leaf | Name | Need | Need, skip unobserved | Kernel proof |
|---:|---:|---:|---:|---:|---|
| 4 | 6 / 1,640 | 4 / 1,720 | 32 / 5,280 | 5 / 1,720 | Checked |
| 8 | 10 / 2,440 | 4 / 3,256 | 512 / 73,280 | 5 / 3,256 | Checked |
| 12 | 14 / 3,240 | 4 / 4,792 | 1,844 / 262,136 (stop) | 5 / 4,792 | Unproved |
| 14 | 16 / 3,640 | 4 / 5,560 | 1,837 / 262,064 (stop) | 5 / 5,560 | Unproved |

At round 8 the two `Need` runs both reach logical depth 1,025, spend
3,655 visits and allocate 99,104 bytes cumulatively. Skipping writes changes
what stays live, **not** that work. At round 14 it skips 32,768 updates but
still spends 229,483 visits. `Strict` uses 229,485 visits at depth 31.
These are not new kernel decisions or evidence of faster project checking.

Replace the initial identity with `x => NatSucc x` (`changeN`). Now each
successor has work left after the argument returns. At round 8 both `Name`
and `Need` with the ownership check use 256 frames. At round 12 both hit
the frame cap at logical depth 10,242, with only 4,792 live semantic bytes.
`Strict` finishes in 14 frames. Avoiding unnecessary memo writes does not
make every delayed computation a tail call.

Frame storage is separate from the modeled semantic heap. On this build
the deep probe reserves 2,048 × 48 bytes for evaluation and up to 97 × 72
bytes for comparing pairs, regardless of how many slots it actually uses.
This isn't an RSS measurement or a general stack-safety guarantee: syntax
and reference-counted values can still be destroyed recursively.

## Can we tell when to evaluate an operand early?

The [selective experiment](../crates/verify/src/kernel/closures/selective.rs)
starts from `Need`, not `Strict`. It asks whether evaluating a closure's
body to a value must demand its parameter. This is different from asking
whether the parameter occurs: `x => skip x` mentions `x`, as does
`x => y => x`, but neither needs `x` to return a value.

The initial `Selective` policy records a yes/no answer on each closure.
Returning the parameter or using it as a function head establishes demand.
Look through annotations and the first operand of `NatSucc` or a captured
**ready** function with a positive answer.
Never unfold a global, force an operand or inspect a second argument to
predict demand. In particular, `x => f (f x)` gets different answers when
`f` is the identity and when it is a constant function. The bit cannot be
cached by source location alone.

Each inspection of syntax or a lexical link costs one visit. After 12
inspections in one prediction, fall back to `Need`; exhausting the shared work
budget instead stops the experiment. The recursive and explicit-stack
machines compare this policy on the same 267 equations, including work
limits and the cost of the prediction itself.

Run the `kernel::closures` command above. These are **physical visits**
including prediction, with the original logical depth limit of 96 and no
call-result cache. The iterative `Need` and `Selective` runs both omit
unobservable updates. `change14` doubles the successor function 14 times.

| Comparison | Strict | Leaf | Need | Selective | Kernel proof |
|---|---:|---:|---:|---:|---|
| `skip (change14 4)` vs `4` | 278,636 | 7 | 7 | 8 | Checked |
| `twice skip (change14 4)` vs `4` | 278,653 | 278,645 | 16 | 21 | Unproved |
| Use `linear14 4` twice in an equality | 238 | 238 | 236 | 315 | Checked |
| `take (repeat14 4)` vs `4` | 229,485 | 229,485 | Depth limit | 229,603 | Unproved |
| `take (change14 4)` vs `16388` | 278,637 | 278,637 | Depth limit | 278,757 | Unproved |

In the successor fold the recursor supplies an already evaluated accumulator.
Each composition can inherit its demand bit. The selective machine finishes
at depth 32 with 16 pending frames and 122 inspections. It doesn't remove
the exponential number of applications. On the duplicate operand it retains
the cache hit but spends 79 extra visits on prediction. The hit still pays
the saved logical cost, for 603 logical visits in total. This is a tradeoff,
not evidence for changing kernel evaluation order or reduction budgets.

### When the callee starts out suspended

Build the same successor function directly: `g0 = x => NatSucc x`,
`g1 = twice g0`, and so on, inlining each previous expression. Compare
`take (gN 4)` with `4 + 2^N`. Unlike the recursor, the ordinary application
of `twice` can **suspend** its function operand. The initial prediction for
`x => f (f x)` no longer has the information it had in the fold. At round
8 `Selective` exceeds depth 96 on an equation the kernel can prove.

`Refresh` tests a third answer: retry if the captured callee is pending
or itself waiting on a callee. On a subsequent application, run the same
bounded prediction again, looking only at results already published by
ordinary evaluation. Read the captured function's current answer; never
recursively refresh it. Once settled, the answer stays on that closure.
The regression tests cover both `take` and `skip` as callees, including
an interrupted prediction followed by a successful retry. No new graph
edges, global cache or call-result memoization are needed.

| Rounds | Strict depth | Selective depth | Refresh depth / frames | Refresh outcome | Kernel proof |
|---:|---:|---:|---:|---|---|
| 4 | 12 | 48 | 21 / 9 | Equal | Checked |
| 8 | 20 | Limit | 41 / 17 | Equal | Checked |
| 12 | 28 | Limit | 61 / 25 | Equal | Unproved |
| 14 | 32 | Limit | 71 / 29 | Beta limit | Unproved |

At round 8 `Refresh` makes 4,500 physical visits including 109 inspections,
versus 4,391 for `Strict`. Its 502 hits still count toward the logical work
total of 7,743. Discovering demand late helps depth but doesn't refund the
beta steps charged for sharing a suspended function. At round 14 a separate
diagnostic raises only the experimental beta limit from 40,000 to 65,536.
It finishes at the same depth of 71 with 49,151 logical beta steps and
278,790 physical visits. None of these probes can establish an equality
for replay.

### How often is demand visible without captures?

This separate census runs after full library replay. Walk lambda sites in
the admitted bodies of linked definition headers, including embedded Std,
but not signatures, generated data members or the prelude seed. Start each
prediction with no known captures. A separate full occurrence scan checks
that the predictor never claims demand for an absent parameter. It isn't
part of the predictor's work budget.

```sh
math="$PWD/../naktam-mathlib"
for file in "$math/Algebra/RationalRing.nk" "$PWD/../naktam-pkgs/main.nk"; do
  CENSUS_FILE="$file" CENSUS_LIBRARY="Mathlib=$math" nix develop --offline -c \
    cargo test --locked --release -j1 -p naktam-verify --lib \
    kernel::closures::selective::project -- --ignored --exact --nocapture --test-threads=1
done
```

| Project | Lambdas | Absent | Demand known | Unknown: returns lambda | Unknown: global head | Other unknown |
|---|---:|---:|---:|---:|---:|---:|
| RationalRing | 1,156 | 255 | 46 | 511 | 296 | 48 |
| naktam-pkgs | 4,257 | 1,148 | 358 | 1,369 | 979 | 403 |

Only 4% and 8% of sites respectively have a positive prediction without
captures. Many bodies return another lambda; their outer parameter can
occur without being demanded until a later application. These are counts
of syntax sites, **not** frequencies of calls or estimates of time saved.

### Demand at actual normalization sites

The [dynamic probe](../crates/verify/src/kernel/incremental/demand.rs) observes
the shared Rust normalizer during a cold elaboration, independent kernel
replay and export. It then repeats the unchanged check using the elaboration
snapshot. The warm pass must do no elaboration reductions and reproduce
the **entire** replay and export counts. Both passes are compared against
clean checking with the observer off, including the pre-replay terms, read
sets, fresh IDs and exported executable. The [counters](../crates/kernel/src/testing.rs)
are only built with `test-support`. They retain no terms or per-site trace,
perform no environment lookups and never select a reduction step.

Run the project loop above with `kernel::incremental::demand::project` as
the test name. The tables here use the copying control described below.
There are two distinct sampling points:

- **Scheduling:** count arguments of ordinary applications before reducing
  the head. A visible lambda is one the existing normalizer already sees,
  including through one transparent definition, annotation or local let.
  Count a skip only when the normalizer actually takes the non-occurrence
  shortcut. The argument is still checked and retained for substitution.
- **Consumption:** count actual beta substitutions, including later lambdas
  consumed in the same application. Earlier substitutions or head reduction
  can expose new lambdas or change the shape of the body. Not all applications
  take a beta step; in particular, constructors and stuck heads needn't.

`Direct` uses the same 12-inspection syntax test as the closure experiment
without known captures. The static census cross-checks both implementations.
`Supplied` additionally looks through consecutive binders when the application
already supplies those operands. The remaining categories distinguish a
returned lambda without enough arguments (`Partial`), a global application
head (`Global`) and `Other`. These are predictions, **not** permissions to
skip checking, and an unknown prediction doesn't imply non-use.

Each entry to `reduce` is charged once, to the innermost visible operand
being normalized, or to `outside` if there is none. A nested visible
operand takes its own visits, not its parent's. This includes literal and
depth-limited entries, not the work inside substitution, cloning, resolving
metas, testing occurrences or comparing normal forms. Counts are neither
fuel nor timings. The special recursor path that selects a handler before
ordinary argument scheduling doesn't itself create operand samples.

| Project and phase | Visible operands | Skipped | Direct | Actual betas | Visits in visible operands | All visits |
|---|---:|---:|---:|---:|---:|---:|
| RationalRing elaboration | 42,246 | 695 | 22 | 42,240 | 968,463 | 2,109,595 |
| RationalRing replay | 6,919 | 242 | 4 | 6,919 | 139,085 | 291,215 |
| RationalRing export | 2,522 | 43 | 2 | 2,521 | 87,072 | 132,576 |
| naktam-pkgs elaboration | 22,499 | 447 | 7 | 24,836 | 273,990 | 1,138,734 |
| naktam-pkgs replay | 7,795 | 1,808 | 3 | 8,419 | 73,832 | 312,528 |
| naktam-pkgs export | 1,148 | 14 | 0 | 1,307 | 4,740 | 41,354 |

`Direct` accounts for **26** reduction visits during RationalRing elaboration
and **7** during naktam-pkgs elaboration. Looking through additional supplied
binders adds zero positives in all six rows. Direct counts also agree at
the second sampling point here, but the tests include a counterexample:
applying `f => x => f x` to `NatSucc` and `4` only exposes the successor
in the second body after substituting the first argument. In general even
the *total* beta count can exceed visible operands, as in naktam-pkgs.

By contrast, `Global` accounts for 932,842 and 269,404 of the respective
elaboration visits attributed to visible operands. To investigate that
group, also record the name at the head of the body and whether one of
its first eight arguments is exactly the parameter. For `x => G (H x)`
the head is `G`, but `x` is **not** forwarded directly; for `x => G y x`
it is. The counts describe the cost of normalizing the incoming operand,
not the cost of running `G`. Per phase, retain at most 1,024 distinct names
of at most 256 bytes each; count overflows without losing aggregate totals.

| Project and phase | Distinct heads | Global visits | Of which forwarded | Forwarded share |
|---|---:|---:|---:|---:|
| RationalRing elaboration | 20 | 932,842 | 53,028 | 5.7% |
| RationalRing replay | 22 | 125,912 | 12,950 | 10.3% |
| RationalRing export | 20 | 82,033 | 560 | 0.7% |
| naktam-pkgs elaboration | 58 | 269,404 | 224,313 | 83.3% |
| naktam-pkgs replay | 66 | 72,052 | 59,304 | 82.3% |
| naktam-pkgs export | 33 | 4,695 | 3,993 | 85.0% |

No names overflowed. The two workloads have different concentrations:

- **RationalRing.** Bodies headed by `Std.Integer.Diff`, `=` and
  `Std.Integer.Same` account for 455,063, 258,101 and 134,685 elaboration
  visits respectively, with just 22 forwarded visits between them. For
  example, [integer addition](../Std/Integer.nk) builds `Diff` from sums
  of projections, not the original parameters. A forwarding shortcut alone
  misses this pattern.
- **naktam-pkgs.** Bodies headed by `All`, `listCons` and `foldList`
  account for 80,416, 57,060 and 31,688 elaboration visits. Of these,
  159,731 are forwarded: 58% of visits inside visible operands, but only
  14% of *all* elaboration visits. The corresponding replay count is
  42,256. This makes list handling a better place to look for repeated
  normalization than the identity-function benchmark.

The probe does **not** establish that any forwarded value is normalized
twice, that it is safe to reuse it in another context, or that a visit has
constant cost. These results argue against deploying the closure predictor
on these workloads without first identifying repeated work in those groups.

### Reusing owned list results

The [next probe](../crates/verify/src/kernel/incremental/demand.rs) separates
two ways a list enters `reduce` again. Count list roots reaching the ordinary
child traversal, not calls that stop at a depth or fuel guard. A flat list
contains only literal `Nat` or `Text` elements; the empty list qualifies.

1. **After substitution.** For up to eight fully supplied consecutive
   lambdas with distinct nonzero IDs, mark the first eight slots of a
   constant-headed body where a parameter directly receives a list. Exclude
   arguments prepended by head reduction. Count only marked slots actually
   visited after beta, not other lists with equal contents. The test-only
   observer compares addresses while borrowing the immutable application,
   never dereferences an address and restores the parent scope on return.
   This is a lower bound on direct re-entry, not a search through arbitrary
   nested terms or proof that every earlier reduction reached normal form.
2. **After construction.** Count the exact list returned by a representation
   step when the normalizer immediately visits that result. Do not count a
   nested list as the result of its parent's step.

On naktam-pkgs the copying implementation gave these counts. Each pair is
**flat list roots / total elements in those flat lists**. The last two
columns are subsets of the first, not extra work to add to it.

| Phase | All flat lists | After substitution | After construction |
|---|---:|---:|---:|
| Elaboration | 23,953 / 91,215 | 247 / 557 | 219 / 1,535 |
| Replay | 8,903 / 37,094 | 76 / 180 | 723 / 6,195 |
| Export | 787 / 2,966 | 2 / 5 | 2 / 27 |

Neither source accounted for any observed list roots in RationalRing. The
previous forwarding counts alone would have overstated the case for caching
substitution results. In particular, the expensive *incoming* term may be
a computation that yields a very short list.

The regular compiler now uses **ownership, not a cache**, at the second
boundary. When [representation](../crates/kernel/src/representation.rs)
successfully constructs `ListCons`, it takes the already owned tail vector,
reserves one additional slot and moves the head out of the discarded
argument spine. Neither payload needs to be cloned for that step. The
[normalizer](../crates/kernel/src/normalize.rs)
can then return a flat literal list by moving the result, with the same
one-step charge as before. All arguments were still checked. A nonliteral
element, exhausted fuel or a depth guard keeps the original reduction path.
The list is still scanned and inserting at the front still shifts elements;
this does not turn a chain of vector prepends into a linear-time operation.

The old implementation remains available only as a test control. Each
project probe checks its proposal and executable against a fresh check
using moves, then verifies cold and unchanged runs of the new code. The
decrease in `reduce` entries must equal the moved roots plus their literal
elements, without changing the observed post-substitution counts.

| naktam-pkgs phase | Copying visits | Moving visits | Avoided |
|---|---:|---:|---:|
| Elaboration | 1,138,734 | 1,136,980 | 1,754 |
| Replay | 312,528 | 305,610 | 6,918 |
| Export | 41,354 | 41,325 | 29 |

This removes 2.2% of replay visits and 0.58% of visits across all three
phases on this project. RationalRing's counts are unchanged. These are not
wall-time estimates: visits don't measure allocations or element shifts.

The focused control builds nested `ListCons` applications over an empty
list of text, then normalizes the same borrowed input 256 times per sample.
It checks equal results before timing. Run with the counters off:

```sh
nix develop --offline -c cargo test --locked --release -j1 -p naktam-verify \
  --lib kernel::incremental::demand::list_scale \
  -- --ignored --exact --nocapture --test-threads=1
```

Medians of six alternating pairs, in milliseconds per 256 normalizations,
in the original release test binary (moving the tail, still cloning the
head). The test build includes inactive observer hooks.

| Elements | Copying | Moving |
|---:|---:|---:|
| 8 | 1.54 | 0.82 |
| 32 | 18.06 | 3.85 |
| 64 | 76.61 | 8.94 |

At 32 elements the non-timing regression checks that only the initial empty
list goes through ordinary list reduction. The 32 newly constructed lists
contain 528 literal positions in total; removing these and the 32 root
calls gives 689 → 129 reduction visits. A kernel test checks that both
string allocations survive the prepend, not just that their text agrees.
Neither test asserts a timing threshold or a speedup for a complete check.

### Can consecutive prepends share one allocation?

There are two different questions here. A sequence of `n` prepends to a
tail of length `m` moves `n*m + n*(n-1)/2` existing vector elements, even
if it never copies their payloads. But counting **all** `ListCons` steps
doesn't tell us how many form one chain. The tail might come from an
unfolding, a fold, a projection or another computation with its own reads
and fuel costs.

The [test-only experiment](../crates/kernel/src/testing.rs) recognizes at
least two saturated applications of the same constructor or the exact
core wrapper `λa. ListCons a`. The latter matters: `listCons = ListCons`
in the prelude elaborates to a lambda over the implicit type, **not** a
bare constant alias. A probe for a bare alias missed even a two-element
source fixture. The experiment requires a common inert type constant,
literal `Nat`/`Text` heads and a flat literal tail. It excludes rewriting
and competing dispatch. It scans without building a work list, then writes
the heads in source order and copies the tail once into a single vector.
It retains no terms between calls. A failed match resumes the ordinary path;
a long failing chain can therefore cause repeated scans.

The direct cost is `2*n + 1` steps (applications, result roots and the
tail root). For the wrapper it is `5*n + 1`: each unfolding, second
application and second visit to the reduced tail root costs a step. The
deepest required visit is at `depth + n`, one level deeper for the wrapper.
Require the whole budget and enough depth **before** batching. In
particular, don't assume exhaustion will leave the original application
untouched. The differential test compares residual terms,
remaining fuel and body reads, including misses, on both sides of the
limits:

```sh
nix develop --offline -c cargo test --locked --release -j1 -p naktam-kernel \
  --features test-support --lib batching_preserves -- --test-threads=1
```

The `list_scale` probe above now runs three controls in alternating order.
These are the medians for moving **both** payloads and for batching in the
same release test binary, in milliseconds per 256 direct chains:

| Elements | Moving | Batching | Positions shifted per chain without batching |
|---:|---:|---:|---:|
| 8 | 0.82 | 0.12 | 28 |
| 32 | 4.19 | 0.49 | 496 |
| 64 | 9.00 | 1.27 | 2,016 |

For `xs = listCons 1 (listCons 2 [3, 4])` and a reflexivity proof of its
value, the probe observed one batch of two heads over a two-element tail
in each phase. Replay visits fell from 48 to 21. These counts omit the
work in the scanner itself. The project test leaves the experimental mode
before independently checking the proposal, reads and executable.

**Neither unmodified project had a single eligible batch** in elaboration,
replay or export. All three sets of visit counts matched ordinary moving
exactly. In particular, the 723 moved list roots in naktam-pkgs replay do
not imply 723 consecutive literal prepends. The chain shortcut stays out
of the regular compiler. Moving the head instead of cloning it needs no
chain prediction or new reduction rule and works with computed tails too.

As a positive control, in a temporary copy of naktam-pkgs, replace the
three compiler names in `src/Bootstrap.nk` with the equivalent chain shown
[below](#measuring-changed-bodies-in-dependencies). In that 53-file check
the probe found three batches in elaboration, one in replay and none in
export. Together they avoided 96 visits and 12 element shifts. Even this
deliberate example affected less than 0.01% of visits.

## Declaration census

The [test-only census](../crates/verify/src/kernel/census.rs) asks how much
checking happens outside one declaration's dependencies. It **does not skip
anything**. It links against symbolic inputs, elaborates every linked item
and runs normal reduced replay before selecting a target. A broken private
proof in an import still fails the check. There is no new CLI mode or cache.

Run from `naktam-lang` (use absolute paths because Cargo runs tests in the
crate directory). The first two commands select different exports of the
same module. No external repository is needed for the regular test suite.

```sh
census() {
  nix develop --offline -c env CENSUS_FILE="$1" CENSUS_TARGET="$2" "${@:3}" \
    cargo test --locked --release -j1 -p naktam-verify --lib \
    kernel::census::project -- --ignored --exact --nocapture --test-threads=1
}
math="$PWD/../naktam-mathlib"
census "$math/Algebra/RationalRing.nk" ring CENSUS_LIBRARY="Mathlib=$math"
census "$math/Algebra/RationalRing.nk" distribute CENSUS_LIBRARY="Mathlib=$math"
census "$math/Logic.nk" stableDec CENSUS_LIBRARY="Mathlib=$math"
census "$PWD/../naktam-pkgs/main.nk" main
census "$PWD/tests/transport.nk" main
```

`core` follows references in the submitted types and bodies, including
inserted evidence, implicit arguments and the entry application. A signature
and definition count once. A data family includes its constructors, generated
eliminators and fold adapter. `observed` additionally follows transparent
definitions unfolded during item checking and global dictionary candidates
examined, even rejected ones. Both closures are transitive and include the
target. Counts exclude the prelude but include linked Std modules. A signed
proof is a declaration with an explicit signature classified at `Prop`; this
does not count unsigned proofs or proof fields inside a data value.

### Measurements

Three fresh release processes per row, sequential, on the working trees of
`naktam-lang` (base `8b6557d`), Mathlib `cf2937b` and `naktam-pkgs` (base
`d5fa56c`). Each probe ran with a 768 MiB address-space limit and 40 s timeout.
Times and percentages are separate medians. Both percentage columns use the
total timed work as denominator; the last column is a subset of the previous
one, not an additional saving.

| File and target | Observed / checked | Signed proofs outside / checked | Timed work | Outside | Outside proofs only |
|---|---:|---:|---:|---:|---:|
| `Logic.stableDec` | 8 / 88 | 42 / 45 | 28 ms | 94.3% | 45.3% |
| `RationalRing.distribute` | 56 / 239 | 95 / 129 | 827 ms | 82.8% | 42.2% |
| `RationalRing.ring` | 126 / 239 | 51 / 129 | 807 ms | 18.6% | 9.1% |
| `naktam-pkgs` `main` | 572 / 804 | 18 / 18 | 1,005 ms | 22.5% | 10.1% |

In `RationalRing`, both targets paid for all 478 headers in 21 files. A
separate consumer importing the module and defining `selected = R.distribute`
reached the same 56 declarations plus `selected`; likewise `R.ring` reached
126 plus `selected`. Across the whole check, 63 linked declarations were
observed unfolding, including two signed proofs. Checking a proof's body at
its declaration is different from unfolding that body at another use.

For `naktam-pkgs`, core references alone reached 554 declarations. Including
observed dependencies added 18. `Std.RecordGadt.replaceTwice`, `readReplace`
and `replaceRead` were the three most expensive outside declarations. The
outside group accounted for 23,271 of 221,802 submitted term nodes. For
`distribute` it was 15,801 of 23,567. `node_bytes` counts only these nodes
times the Rust `Term` size, not string contents, spare capacity, solver state,
temporaries, or process memory.

### Interpretation

The timers sum wall time within declaration headers, including observation
overhead, not linking, prelude initialization, whole-batch validation, final
executable export or reporting. `elab_us` and `replay_us` separate the two
passes. They are **not measured speedups**. The graph describes this run;
it cannot certify that removing a declaration preserves name resolution,
negative search results, implicit inference, or the same proof. In particular,
it is neither a cache invalidation key nor a replacement for replay.

### Control: change the module boundary, not the checker

In two temporary directories, use this same consumer:

```haskell
!{ R = "Rationals.nk", Q = "Std/Rational.nk" }
doubleProduct : (x : Q.Rat) -> (y : Q.Rat) -> Q.Same (Q.mul x (Q.add y y)) (Q.add (Q.mul x y) (Q.mul x y))
doubleProduct = x => y => R.distribute x y y
{ doubleProduct }
```

Before: copy `Algebra/RationalRing.nk` to `Rationals.nk`. After: keep the
same definitions through `distribute` and export only that theorem. Move
`ring` and the `RationalSum` and `RationalMul` imports into `Full.nk`, which
imports the smaller module and re-exports both results. No changes to the
Mathlib checkout or the proof of distributivity are needed.

| Consumer | Files | Declarations checked | Observed | Median full CLI check |
|---|---:|---:|---:|---:|
| Original module | 22 | 240 | 57 | 0.951 s |
| Smaller module | 19 | 219 | 57 | 0.522 s |

These are uninstrumented release `check --reduced` wall times, five fresh
processes per side alternating which runs first, with a 512 MiB address-space
cap. This consumer checked **1.82× faster**, not a general speedup. Both
versions and `Full.nk` passed default and reduced checking. Adding an unused
`broken : 1 === 2` with `broken = Refl` to `Full.nk` failed both checks.
The smaller import avoids checking a group of expensive declarations; it
does not change the requirement to check every declaration in linked files.

## Reusing elaboration without skipping replay

**Status: read-tracking experiment paused, test-only.** The separate
[production session](CHECK-SESSIONS.md) uses header prefixes and dependency-closed
imported modules.
The [package revision experiment](#reuse-across-independently-resolved-package-revisions)
is the stopping point. A private payload edit or single constructor rename
rechecks 3 of 1,599 headers in that fixture. Adding a branch still rechecks
the 1,473-header suffix. Keep that conservative fallback. Neither the
production session nor compiled artifacts rely on this experimental rejoin.

If package workloads justify revisiting branch additions or removals, start
with the `branch` revision in `naktam-pkgs/tests/package_scale.py`. Before
narrowing the fallback, add rejection cases for a newly non-exhaustive match,
a stale fold handler and a newly ambiguous dictionary. Compare both edit
directions against clean elaboration and diagnostics, and retain full replay.

The [incremental experiment](../crates/verify/src/kernel/incremental.rs)
keeps one successful proposal in memory, not one checker per declaration.
The first check still elaborates everything. On an edit it restores the
longest safe **prefix** of linked headers, then checks the changed header.
It can resume reuse at the next header if the new elaboration has the same
effects, or if that header did not inspect what changed. Signatures and
definitions are separate headers. The latter experiment tracks reads during
elaboration; the census above is **not** a dependency cache.

- Changes to input keys or store shapes force a fresh elaboration. Each
  header must also have the same direct dictionary imports in **its own
  namespace**. A visibility change forces a fresh check there, including
  when the old selected dictionary still exists. An unrelated library can
  retain its prefix. Inserting a new declaration invalidates the suffix.
- Header equality includes resolved names, local lookup candidates, patterns,
  annotations and bodies. The linker assigns each file a base following the
  previous file's text. Lengthening the entry file can therefore move every
  imported item. The initial experiment lost the entire prefix in this case.
  The [relocation check](../crates/verify/src/session/relocate.rs)
  permits one uniform translation of all locations in a header and then
  requires exact equality. Restored globals use the current spans; dictionary
  binder locations move with the header that introduced their IDs.
- Both literal-list caches are append-only, but seeing a later entry early
  can change which reductions fit the budget. The probe records when each
  name was first cached, separately for ordinary computation and simplification
  with laws. It restores just those keys visible at the cut. When a changed
  header populates a cache, the mode and keys have to agree, not just the
  count. Changes to literal values must either stop reuse or invalidate
  readers, as described below. No unifier solutions or pending goals are reused.
  The test hook scans keys when a cache grows. A production version should
  record insertions directly to avoid repeated scans on many small additions.
- **Every successful elaboration goes through a fresh kernel seeded only by
  the prelude**, submitting all current headers, even on an exact hit. A
  failed edit doesn't replace the last successful proposal. A negative test
  replaces a cached proof with a natural number: replay rejects the corrupted
  proposal despite a full elaboration hit.

The [regressions](../crates/verify/src/kernel/incremental/tests.rs) compare
executable definitions, types, binder IDs and usage masks, entry, order,
layouts, recursors, symbolic inputs and operation tables with a clean
verification. A separate uncut elaboration compares the actual proposal
**before erasure**, including proof bodies, fresh-ID marks, dictionary binder
locations and cache contents. Public type displays and verbose failures must
also agree, including diagnostic spans. This is an in-process verification
experiment only. It doesn't cache editor information, persist proposals, or
change `naktam check`.

Run the optional edit probe from `naktam-lang` on an entry whose last item
is a definition:

```sh
incremental() {
  nix develop --offline -c env CENSUS_FILE="$1" "${@:2}" \
    cargo test --locked --release -j1 -p naktam-verify --lib \
    "kernel::incremental::${PROBE:-project}" -- --ignored --exact --nocapture --test-threads=1
}
math="$PWD/../naktam-mathlib"
incremental "$math/Algebra/RationalRing.nk" CENSUS_LIBRARY="Mathlib=$math"
incremental "$PWD/../naktam-pkgs/main.nk"
```

The probe relinks the source on each pass, without modifying the file. It
checks the original, then compares two ways of checking it again:

- `restore` reinstalls every header in a fresh elaborator as a control.
- `unchanged` borrows the proposal and copies the saved type displays.
  This requires exact equality of the **whole linked program**, including
  spans, imports, keys and store shapes. It skips restoring bindings, caches
  and dictionary registrations. The [submission builder](../crates/verify/src/submit.rs)
  still takes the current headers and makes no use of cached kernel judgments.
  The forged-proof regression exercises both paths.

The probe then wraps the final definition in `{ probeLocal = 0; ... }` and
changes `0` to `1`. The first edit shifts imported spans; the second preserves
source length. All five passes run in the same process. Timers include any
context reconstruction, snapshot management, instrumented kernel replay and
executable export. They exclude prelude initialization, linking and the
separate clean oracles. These measure the prototype, **not CLI latency**.

Original prefix-only experiment, before direct submission (`Unchanged` here
means restoration). Medians of three sequential release runs per project
(768 MiB virtual memory cap per test process, 40 s timeout):

| Project | First | Unchanged | Longer edit | Same-width edit | Reused after either edit | Replayed each pass |
|---|---:|---:|---:|---:|---:|---:|
| Mathlib `Algebra/RationalRing.nk` | 869 ms | 155 ms | 278 ms | 276 ms | 477 | 478 |
| `naktam-pkgs/main.nk` | 1,031 ms | 304 ms | 309 ms | 310 ms | 1,414 | 1,415 |

Peak test-scope memory was under 30 MiB for Mathlib and 125 MiB for the
package project, including the clean-check controls. One snapshot limits the
number of retained revisions, not the byte size of a large program. These
are favorable **late edits** from the prefix-only experiment.

With keyed reads and the shared declaration batch, three more sequential
runs under the same limits gave the following medians. Compare the two
unchanged passes **within this version**, not across versions.

| Project | First | Restore | Borrow | Longer edit | Same-width edit | Replayed each pass |
|---|---:|---:|---:|---:|---:|---:|
| RationalRing | 895 ms | 169 ms | 158 ms | 289 ms | 293 ms | 478 |
| naktam-pkgs | 1,046 ms | 307 ms | 291 ms | 315 ms | 314 ms | 1,415 |

The difference is modest. Even without reconstructing the elaborator, we
still compare the linked programs, build a submission, replay it and export
the executable. The direct path also retains a copy of the type displays
in the checkpoint. Neither path reuses an executable.

### Rejoining after early and middle edits

The first policy (`Equal`) only bridges equivalent proposals. A signature
must preserve its lowered type and classification as a proposition. A
definition must preserve both the type and the entire proposed body (and
the entry application for `main`). In both cases, dictionary binder markers
must agree. Changed data headers, insertions, deletions and genuine body
changes still invalidate the suffix under this policy.
In particular, replacing `Refl` with `sym Refl` is not a hit just because
the theorem's statement stayed the same.

Clean and incremental checks use the same [declaration loop](../crates/verify/src/lib.rs).
One batch borrows the linked program and holds the symbolic inputs and set
of failed signatures across cuts. Checking one dirty header no longer copies
the program's import table or rebuilds the input shape. After an error we
check the rest without reuse: a failed signature suppresses its definition
even in a later range, without restarting or duplicating diagnostics. Export
references and deferred editor information are handled once at the end.

An exact comparison of the fresh-ID counter worked for early edits but
missed both middle edits below. Putting a block around a lambda allocated
two extra IDs. In `Std.Setoid.symmetric` neither was retained in the body;
in `Std.C.schedule` some later binders inside the body moved too. Keeping
the old counter would give different raw results from a clean check.

The [ID translation](../crates/verify/src/kernel/incremental/rebase.rs) keeps
earlier IDs fixed. Within a changed allocation interval it pairs surviving
IDs in increasing order, then requires **structural equality after translation**,
not just convertibility or equality after erasure. Order matters to scoping
and inversion. In a subsequent unchanged run it shifts every allocation by
the counter difference, translating occurrences, binders, dictionary markers
and per-header cursors. Several such intervals can compose, including changes
that cancel. An unknown ID from inside an interval, an ID-derived spelling
that would move, a residual front-end node or arithmetic overflow prevents
reuse. If translation fails during restoration, discard the partial checker
and retry from the original prefix.

```sh
PROBE=positions incremental "$math/Algebra/RationalRing.nk" CENSUS_LIBRARY="Mathlib=$math"
PROBE=positions incremental "$PWD/../naktam-pkgs/main.nk"
```

The probe wraps the first definition at or after the beginning and midpoint
of the **linked** program in a redundant block. These are edits to the linked
syntax tree, including embedded Std, not edits on disk. Each comparison
starts from the original program in the same process and checks the reverse
edit as well. Timings include full replay and export but not the clean oracles.

Medians of three sequential release runs per project (768 MiB address-space
limit, 40 s per process, header positions start at zero):

| Project and edited definition | Position | Prefix only | Rejoin | Reused before → after | Replayed |
|---|---:|---:|---:|---:|---:|
| RationalRing, `Std.Bool.not` | 1 | 857 ms | 165 ms | 1 → 477 | 478 |
| RationalRing, `Std.Setoid.symmetric` | 239 | 807 ms | 169 ms | 239 → 477 | 478 |
| naktam-pkgs, `Std.Object.Store` | 1 | 1,002 ms | 323 ms | 1 → 1,414 | 1,415 |
| naktam-pkgs, `Std.C.schedule` | 707 | 808 ms | 348 ms | 707 → 1,414 | 1,415 |

The largest test scopes, including forward and reverse clean comparisons,
were under 38 MiB and 151 MiB respectively. The four edits each required
one header of elaboration. This is not a claim about arbitrary edits: the
proposal has to agree after translation. The prefix-only baseline here uses
the same cache tracking and replay instrumentation as the rejoining run.

### Editing an imported source

```sh
PROBE=imports incremental "$math/Algebra/RationalRing.nk" CENSUS_LIBRARY="Mathlib=$math"
PROBE=imports incremental "$PWD/../naktam-pkgs/main.nk"
```

This probe changes the in-memory workspace source for the non-Std imported
body nearest the midpoint and relinks after each edit. Inserting two spaces
between the `=` and the body moves the body without moving the binding. A
single translation cannot account for both spans, so that header really is
rechecked. The next edit inserts an **unexported, unreferenced** declaration
`unusedBroken : 1 === 2` with `unusedBroken = Refl` in the same dependency.

| Dependency | Position | Reused after spacing edit | Reused after undoing the bad proof | Replayed on each success |
|---|---:|---:|---:|---:|
| Mathlib `Algebra/Laws.nk` | 361 | 477 | 478 | 478 |
| naktam-pkgs `src/Linux.nk` | 876 | 1,414 | 1,415 | 1,415 |

Both bad edits failed during elaboration, before replay, and the diagnostic
located exactly `Refl` in the edited import. Neither failure displaced the
last successful snapshot. These projects use symbolic input shapes; no
package is realized and none of the dependency files are written.

### Why replay alone is insufficient

The dictionary regression changes a library's exports from `{ same, nat }`
to `{ same, alt }`. The linked header trees are **identical**, including
spans. Only the caller's visible implementations changed. In the negative
control, a fresh kernel accepts the old choice of `Lib.nat` under the new
headers: it is still a well-typed argument. The correct new source selects
`Lib.alt`. Exporting both must instead report ambiguity. The session reuses
the eight library headers, rechecks `main`, and agrees with clean checking
in both cases.

Replay establishes the typing of a proposal, **not that the source would
produce it**. For a genuinely changed body, neither a successful replay nor
an absent edge in the census establishes that a later proposal remains the
same. For example, [alias exposure](../crates/verify/src/infer.rs) and
[record-family classification](../crates/verify/src/dictionary.rs) inspect
definitions outside the normalizer's unfolding counter. Treating all proofs
as opaque after checking their statements would be a language decision, not
a cache optimization. The probe makes neither assumption.

### Changing a body, not just its spelling

The `Reads` policy keeps the previous successful elaboration's per-header
lookups. A reference to `n` in `alias = n` needs its type, but need not open
its body. Checking `law : alias === 4` with `law = Refl` does need its body.
After `n = 4` becomes `n = 5`, the reference can be reused, **the proof
cannot**. The declaration being edited is always checked, including an
unreferenced proof. This does not make verification lazy on the first run.

- The elaborator passes a [keyed view](../crates/verify/src/bodies.rs), not
  a definition map, to alias exposure, record-family search and map adapter
  specialization. In tests it uses the same [lookup](../crates/kernel/src/representation.rs)
  as argument-demand prediction, ordinary reduction and compact list dispatch.
  The [body trace](../crates/kernel/src/testing.rs) records the key before
  lookup, including misses and literal-cache hits. During tracing, a read
  outside a header is an error, not a dependency of the previous header.
  The unfolding census is separate; the trace ends before kernel replay.
- Membership and installation in the **definition** map don't expose terms.
  They rely on an unchanged sequence of definition names. Constructors have
  no definition bodies. Expanding a newly installed definition does read its
  own body and records its name.
- When a same-name definition changes but its type and candidate registration
  agree, mark the name as changed. A later matching header may be reused
  only if its recorded body reads are disjoint from the changed names. After
  rechecking a reader, compare its effects and **replace** its read set even
  when the result is identical. A branch switch can leave the same proof
  while making it depend on a different value. The clean oracle compares
  body, type and layout reads, candidate registrations and the proposals
  themselves.
- An edit may introduce or remove private binders. When the full allocation
  intervals cannot be paired, translate only the interface and mark the
  body changed. A non-reader cannot have copied those private binders. A
  missing translation during restoration still forces a prefix-only retry.
- A changed literal may be cached under an unchanged alias. Invalidate reads
  of **that key** too: a later cache hit can see the alias without ever
  seeing its source. A regression changes a list behind a warmed alias and
  verifies that the later false proof fails before replay.
- A family may change directly, or because its declaration depends on an
  edited body. Re-elaborate it as a unit. Rejoining requires the same family
  name, parameters, family type, branch count, slot layouts and fold adapter
  body. At most one constructor name may change in place. The generated
  recursor layouts must agree exactly after replacing just that branch tag
  in the comparison. Never substitute a name in a cached term. A constructor
  or generated handler **type** may differ: invalidate its readers through
  the [test-only global map](../crates/verify/src/global_reads.rs).
  Indexed constructor search reads the types of eligible candidates, even
  rejected ones. Changing the index of a previously rejected candidate can
  make a formerly unique choice ambiguous, without changing the old term's
  explicit references. The regression checks rejection before replay.
- On a rename, invalidate reads of **both** global keys, including a missing
  key in a duplicate-name check or primitive application. Record layout reads
  separately: a function using `Boxed` as a type need not see its branches.
  Coverage and dictionary search read the family's ordered branch list;
  lowering and reduction can inspect recursor tags or constructor slots.
  A failed constructor lookup matters even in normalization: it affects
  whether an application consumes fuel. A regression makes a formerly hidden
  constructor visible to search without changing the import set. The old
  search skipped its type entirely, yet the new call must reject ambiguity.
- Iterating or cloning the map counts as reading every type. The one
  exception is the disposable lowering check: it receives a complete copy,
  but consumes it and returns only a verdict and the names looked up via
  `Environment::global_type`. Merge those reads even on failure, including
  misses. Only the domains of the family and recursor tables, not the
  constructor table, are fixed. Replay neither produces nor uses these
  dependencies.
- The same global map tracks users of **inferred** definition types, which
  cannot be registered candidates either. Changing `value = 4` to
  `value = True` changes the inferred type of `alias = value` even though
  the alias body is identical. Recheck users of the alias's type in turn.

This is deliberately a restricted case of dependency tracking. Changes to
signed types, registrations, header identities, branch counts or order,
slot layouts, cache key sets or symbolic input shapes still trigger
conservative fallback. The frozen
kernel boundary still exposes raw maps. A [source guard](../crates/verify/tests/definition_access.rs)
checks the inventory of direct accesses in both implementations, including
borrows, destructuring and macro arguments. It does not expand macros or
prove that all dependencies are tracked. New access paths still need review:
comparing two traces cannot detect a read omitted by both. This prototype
does not authorize production or persisted reuse.

### Measuring changed bodies in dependencies

Using the `incremental` helper above, select an unambiguous imported file
suffix and a unique source fragment. Each edit is in a separate workspace
in memory. Replacing `bash` with `sh` is a type-checking experiment, not a
claim that the resulting packages would build. No builders are run.

```sh
ring="$math/Algebra/RationalRing.nk"
pkgs="$PWD/../naktam-pkgs/main.nk"
PROBE=bodies incremental "$ring" CENSUS_LIBRARY="Mathlib=$math" \
  EDIT_FILE=/Algebra/IntegerRing.nk \
  'EDIT_FROM=zeroPlusProduct = n => evidence' \
  'EDIT_TO=zeroPlusProduct = n => sym (sym evidence)'
PROBE=bodies incremental "$ring" CENSUS_LIBRARY="Mathlib=$math" \
  EDIT_FILE=/Algebra/IntegerRing.nk \
  'EDIT_FROM=one = Z.Diff 1 0' 'EDIT_TO=one = Z.Diff (0 + 1) 0'
PROBE=bodies incremental "$pkgs" EDIT_FILE=/src/Bootstrap.nk \
  'EDIT_FROM=(P.store inputs.bash) "bash"' 'EDIT_TO=(P.store inputs.bash) "sh"'
PROBE=bodies incremental "$pkgs" EDIT_FILE=/src/Bootstrap.nk \
  'EDIT_FROM="cc", "gcc", "c++"' 'EDIT_TO="gcc", "cc", "c++"'
PROBE=bodies incremental "$pkgs" EDIT_FILE=/src/Bootstrap.nk \
  'EDIT_FROM=["cc", "gcc", "c++"]' 'EDIT_TO=listCons "cc" (listCons "gcc" ["c++"])'
```

`Equal` stops at a different proposal; `Reads` propagates changes to
readers. Both include the same lookup instrumentation, snapshot maintenance,
full independent replay and export. Neither includes linking or the separate
clean oracles. The probe verifies that the edited proposal actually changed,
checks the reverse edit too, and starts each timed pass from the original.

Medians of three sequential release runs per case (768 MiB address-space
limit, 40 s timeout for each process). `Reused` counts elaboration headers,
not kernel judgments. A signature and its body count separately.

| Entry and edit | Position | `Equal` | `Reads` | Reused before → after | Replayed |
|---|---:|---:|---:|---:|---:|
| RationalRing: `zeroPlusProduct` proof | 403 | 707 ms | 168 ms | 403 → 477 | 478 |
| RationalRing: expression for `one` | 401 | 690 ms | 343 ms | 401 → 471 | 478 |
| naktam-pkgs: `fromDrvs` executable name | 136 | 1,051 ms | 332 ms | 136 → 1,414 | 1,415 |
| naktam-pkgs: `build` tool order | 140 | 1,042 ms | 605 ms | 140 → 1,354 | 1,415 |

The largest test scopes including the clean controls were below 42 MiB for
RationalRing and 164 MiB for naktam-pkgs. These are warm **prototype**
measurements, not command-line speedups. For example, `zeroPlusProduct` is
used by `unit`, but `unit` only needs its declared type in this elaboration.
In contrast, six later headers inspected `one`'s body and all six ran again.

The tool-order edit shows why counting only direct readers is insufficient.
Three later headers inspected `src.Bootstrap.build` directly. The initial
body-only experiment reused 882 headers before a literal-cache difference
at `src.Linux.#cc`. Tracking the changed cache keys raised reuse to 1,108;
the next stop was `src.Stdenv.Stage`. Tracking generated handler types then
reached 1,176 before `src.Seed.build`. Tracking inferred types reached the
end without a forced suffix: **61 headers elaborated, 1,415 replayed**.
These are conservative invalidations, not a claim that every rechecked
header would otherwise have changed its proposal.

The last command changes the same body but preserves tool order. The
ordinary normalizer (no experimental batching) produced a different
proposal for `build`. `Equal` reused 140 headers. `Reads` rechecked only
`build` and its three readers, reusing **1,411 of 1,415**. In contrast,
reordering the tools still reused 1,354. Both edits and their reversals
agreed with clean checking and replayed all 1,415 headers. This distinguishes
propagation through observed changes from invalidating the entire dependency
graph whenever the text of `build` changes.

Repeating the tool-order edit after the keyed lookup and batch changes
gave medians of 1,021 ms (`Equal`) and 577 ms (`Reads`) over three runs.
All three reused 1,354 headers under `Reads` and replayed all 1,415. The
main effect of sharing the batch is removing repeated work by construction,
including the restart after an invalid signature; these timings do not
isolate its contribution.

### Profiling independent replay

Use the `incremental` helper above with `PROBE=phases`:

```sh
PROBE=phases incremental "$math/Algebra/RationalRing.nk" CENSUS_LIBRARY="Mathlib=$math"
PROBE=phases incremental "$PWD/../naktam-pkgs/main.nk"
```

The [probe](../crates/verify/src/kernel/incremental.rs) checks the linked
program first. After an untimed capture census it submits the same proposal
three times each with and without [timing hooks](../crates/kernel/src/testing.rs)
active. Each submission has a new prelude-only kernel. The test compares
the exported terms, types, layouts, order, operation tables and entry on
every pass. No linking,
elaboration, kernel seed construction or per-header unfolding census is in
these timings. `plain_us` measures the whole call, including teardown.

- Replay includes declaration validation, reserving IDs, checking all headers
  and installing the admitted definitions. Export starts only after success.
  It includes normalizing admitted definition types, producing executable
  terms, computing binder usage and collecting layouts.
- Each `nf` time is a **subset** of its phase. Only outermost `nf` calls
  are counted, so a recursive call during constructor elimination doesn't
  count twice. This is not all conversion work: for example structural
  comparison after normalization is outside those clocks. No absolute time
  threshold is asserted by the tests.
- The `work_us` diagnostics split replay/export into declaration-list
  validation, the largest-binder scan, definition preflight, body checking,
  data declarations and term serialization. These are inclusive stopwatch
  samples from a separate profile run, not exclusive CPU samples. `checking`
  contains `nf`; `serialization` excludes map/layout construction; validation
  and preflight also contain structural traversals. Conversion reports its
  outermost recursive structural equality separately; substitution reports
  owned replacements. Both include their nested time inside `checking` and
  must not be added to it. The fields are for finding the next experiment,
  not totals to add to the phase duration.
- `calls` records inclusive and exclusive timings for the recursive replay
  operations `check`, `infer`, application, let-body and conversion. A call's
  exclusive time subtracts instrumented child operations, not `nf` or other
  work clocks. Each operation can be nested inside another; don't add their
  inclusive values. These checks require the verifier's `test-support`
  build. `plain_us` is the unprofiled control in that same build and includes
  inactive call-clock probes; it is not a production CLI measurement.

For checked blocks, `let_body` keeps scoped RHS values only until their body
has been checked. It no longer keeps a second owned copy of each RHS just in
case the inferred result needs it: that restoration copy is used only when
inferring a result type. In inference mode retain the original copies without
scanning every nested let suffix for occurrences; such scans would be
quadratic. Grouped text manifests still use their separately normalized list
as the temporary value. No RHS is skipped or checked less often.

On three sequential naktam-pkgs profile runs, `let_body`'s inclusive time
was 339–349 ms and its time exclusive of instrumented child calls was
20.9–21.8 ms across 145 invocations. Before eliminating the checked-result
RHS copies, the corresponding exclusive samples were 24.1–26.4 ms. Median
whole replay was 489 ms before and 481 ms after, too close to treat as a
reliable end-to-end improvement. Those profile runs had the test-support
call clocks enabled, so I separately compared fresh production CLI processes
against the release executable saved from this same checkout just before the
change. Three alternating `check --reduced` runs per source gave:

| Source | Before | After | Ratio |
|---|---:|---:|---:|
| `tests/transport.nk` | 143 ms | 141 ms | 1.02x |
| RationalRing | 1,555 ms | 1,536 ms | 1.01x |
| naktam-pkgs | 2,033 ms | 1,717 ms | 1.18x |

All stdout/stderr hashes matched for every paired check. The first scoped run
peaked at 130,596,864 bytes. A follow-up of five more alternating package
pairs did **not** reproduce the 18% difference: its medians were 1,947 ms
before and 1,909 ms after (1.02x), with substantial variation between pairs.
The measured timings are therefore inconclusive for end-to-end speed; retain
this small copy-elision for reducing work and live values, not on a claim of
a dependable whole-check speedup. The before and after executable SHA-256
prefixes were `62e5454fee64` and `42dddee9b68f`, respectively.

Three fresh-process resident-set samples per binary were also indistinguishable
at this precision: 96,468–96,488 KiB before and after. The copy removal is
therefore an allocation-structure improvement, not a measured peak-RSS
reduction. No memory-speedup claim is warranted.

As a more targeted control, a temporary 64-binding block gave every checked
local a 256-element natural-number list RHS and returned `0`. The five-pair
alternating medians were 161 ms before and 157 ms after. Stdout and stderr
matched, but the difference is small and includes parse/elaboration, so this
is supporting evidence only. The fixture stayed in `/tmp` rather than
becoming a benchmark API or a language test.

The same probe counted 132,821 owned substitutions, about 141,000 conversion
calls, and about 151,000 `check` calls per replay. An experimental prescan
found no target in 106,780 substitutions, but repeated real-project replay
timings did not improve consistently. That extra full-tree walk was removed;
substitution remains unchanged. This is evidence against deploying the
prescan simply from its hit rate.

The [owned substitution path](../crates/kernel/src/normalize.rs) uses the
fact that after peeling a lambda or a dependent product we often own the
entire remaining term. Instead of allocating a new tree and immediately
throwing away the old one, update occurrences in that tree. Replacements
are still copied at each use. Capture avoidance and application flattening
use the existing borrowed operation. This does not change argument checking,
reduction order, fuel or the depth limit. It needs neither a language-level
ownership restriction nor a cache of open terms.

Outside the timed loop the clean comparison also runs each nonzero owned
substitution through borrowed `subst` with a separate fresh supply starting
at the same ID. Both the raw term and the final counter must agree. The
[direct test](../crates/kernel/src/normalize.rs) includes collisions in both
halves of a product, shadowing, repeated and absent targets, and non-flat
or empty applications. The two paths share the capture predicate; this is
not an independent proof of that predicate.

Two release processes per version and project, each with three paired kernel
checks (six observations per column, sequential, 768 MiB virtual memory cap).
Medians in milliseconds; each cell is borrowed-only → owned where available.
Phase medians are measured separately from the plain call, not subtracted
from it. The first baseline probe used the same clocks with a different phase
marker; the final probe explicitly switches to export after replay.

| Project | Plain `recheck` | Replay | of which `nf` | Export | of which `nf` |
|---|---:|---:|---:|---:|---:|
| RationalRing | 280 → 243 | 196 → 169 | 145 → 127 | 87 → 73 | 84 → 69 |
| naktam-pkgs | 556 → 461 | 524 → 434 | 168 → 140 | 31 → 28 | 18 → 16 |

The number of outermost normalizations was unchanged on each pass: 9,122
in replay and 323 in export for RationalRing; 19,804 and 812 respectively
for naktam-pkgs. The differential control compared 190,333 substitutions
for RationalRing and 231,697 for naktam-pkgs per probe, including the
separate uncut elaboration. On RationalRing almost all the cost of export
was normalizing types. On naktam-pkgs most replay time was **outside**
`nf`; the profile doesn't identify all the work in that remainder.

Unlike the incremental cache, owned substitution is used by the regular
compiler. Separately, [check-speed](../crates/xtask/src/bench/mod.rs) with
`--reduced` and `--library Mathlib=../naktam-mathlib` alternated fresh CLI
processes (three checks per executable, same sources and diagnostic output).
Median wall time: `tests/transport.nk` 137 → 142 ms, RationalRing 1,758 →
1,488 ms, naktam-pkgs 2,106 → 1,919 ms. Compare only within this run; the
machine load differed from the earlier incremental experiments. The small
transport case did not show a speedup. The depth-14 `demand` example still
ran out of conversion budget on both builds; it used 38,448 → 35,292 KiB
peak RSS. Reusing the tree is not sharing the computation of a repeated
argument.

### Does a telescope need a delayed environment?

The [application probe](../crates/kernel/src/tests.rs) alternates a named
natural-number parameter with a proof of that number's reflexivity. The
result mentions the first parameter. All arguments are supplied and every
proof is checked. Each sample includes eight applications of the same type
with a fresh owned copy for each application, not parsing or elaboration.

```sh
nix develop --offline -c cargo test --locked --release -j1 \
  -p naktam-kernel --no-default-features --lib tests::telescope_scale \
  -- --ignored --exact --nocapture --test-threads=1
```

The first experiment kept checked, closed arguments in a substitution list
across visible products. It instantiated just the next domain, flushing the
list before an open argument, a computed head or a partial result. Open
arguments can force capture avoidance *before* checking the next argument,
so deferring them could change fresh IDs. A differential run compared each
exposed domain, the materialized result and fresh supply with eager
substitution. It crossed 3,780 domains on RationalRing and 85,058 on
naktam-pkgs without a disagreement. Despite a large improvement on the
long synthetic chain, this version didn't improve the real-project kernel
measurements. The compiler **does not keep that environment**.

The simpler fix is in [capture detection](../crates/kernel/src/normalize.rs).
For a compound replacement it is useful to look for the target in the body
before walking a potentially large replacement. For a constant or literal,
that search can never lead to a rename. The old code nevertheless searched
separately under each binder, repeatedly visiting the same suffix. Return
false for leaves without local occurrences, including meta and certificate
slots (their numeric IDs are not local occurrences). This is syntactic
substitution, not a query about what a meta might later solve to. An actual
local still requires the identity and occurrence tests. No budgets, checking
order or substitution scopes change.

In [elaboration](../crates/verify/src/infer.rs), the occurrence test for
scheduling an explicit argument is needed only when its domain contains
metas. For an anonymous arrow, move the owned result instead of cloning it
through substitution for ID zero. The argument is still checked, including
when the function ignores it.

With the same probe compiled against both versions, five alternating release
trials gave the following medians (microseconds per eight applications).
These are direct kernel calls on generated terms. In particular, the last
row is **not** an end-to-end source check.

| Value/proof pairs | Before | After |
|---:|---:|---:|
| 8 | 82 | 64 |
| 32 | 1,085 | 296 |
| 64 | 6,708 | 681 |
| 128 | 49,419 | 2,267 |

The corresponding source stress case defines one function returning its
first natural and calls it 32 times. Generate a file in a temporary directory
with this Bash snippet, then use `cargo xtask check-speed --reduced --runs 5`
with the two release binaries and `--source` for that file:

```bash
for width in 8 32 48; do
  {
    printf 'keep : '
    for ((i=1; i<=width; ++i)); do printf '(x%d : Nat) -> (x%d === x%d) -> ' "$i" "$i" "$i"; done
    printf 'Nat\nkeep = '
    for ((i=1; i<=width; ++i)); do printf 'x%d => p%d => ' "$i" "$i"; done
    printf 'x1\n'
    for ((j=0; j<32; ++j)); do
      printf 'value%d = keep' "$j"
      for ((i=1; i<=width; ++i)); do printf ' %d Refl' "$((i+j))"; done
      printf '\n'
    done
    echo 'main = value0'
  } >"width$width.nk"
done
```

Fresh CLI wall-time medians at 8, 32 and 48 pairs were respectively
73 → 72 ms, 191 → 168 ms and 438 → 364 ms. At 64 pairs both versions
rejected the source at the same parser nesting limit before checking.
Five alternating checks of `tests/transport.nk`, RationalRing and
naktam-pkgs gave 70 → 70 ms, 803 → 801 ms and 980 → 969 ms. These
last differences are small; don't extrapolate the synthetic speedup to
ordinary projects. The separate depth-14 demanded fold still failed to
establish evidence on both builds.

The same naktam-pkgs replay profile also counted application and substitution
shape. Across each of three runs it checked 125,532 application arguments;
119,619 followed a named (`id != 0`) `Pi` after exposing the type, including
24 of the 25 cases requiring normalization. This counts possible dependencies,
not free occurrences; the old pre-normalization counter missed those 24.
The 132,821 owned substitutions visited 1,196,716 term nodes, replaced
45,002 locals and entered the conservative binder/spine fallback 93 times.
Normalizing a non-`Pi` is too rare to target. Substitution visits are a
more plausible target, but the earlier target-absence pre-scan experiment did
not produce a reliable timing improvement and was removed. These counts alone
do not justify changing substitution semantics or adding retained free-variable
metadata. The counters are test-only and were collected on the same replay
profile; timings with these extra per-node counters are not comparable to the
prior phase timing samples.

A second census on RationalRing (478 headers) found 13,110 application
arguments, of which 12,847 followed a named `Pi`, including all 113 exposed
by normalization. It made 30,299 owned substitutions traversing 580,823 term nodes,
with 30,019 replacements and 94 capture/spine fallbacks. Compared with
naktam-pkgs, substitutions are fewer but average more visited nodes per call.
Both projects have a small count of fallback reconstructions, so reducing that
fallback is unlikely to help broadly. This is still only a shape census; it
isn't evidence that a new traversal strategy will improve wall time.

A fresh, single-run validation on the current profiling build repeated the
position probe and the actual imported-source edits. These are correctness
checks, not stable timing samples. The early and midpoint redundant-block
edits on both projects rejoined at 477/478 and 1,414/1,415 headers under
`Equal`; each direction was compared with clean checking and replayed all
headers. Editing RationalRing's `IntegerRing.one` body from `1` to `0 + 1`
invalidated six observed readers: `Reads` reused 471/478 versus 401/478 for
`Equal`. Reordering the compiler list in naktam-pkgs invalidated its three
observed readers: `Reads` reused 1,354/1,415 versus 140/1,415 for `Equal`.
Both changed-body probes also reversed the edit and checked each result against
a clean elaboration and independent full replay. Imported-source whitespace
edits in `Algebra/Laws.nk` (position 361) and `src/Linux.nk` (position 876)
reused all but the edited header; undo restored full reuse. Inserting an
invalid unused proof in each dependency failed at the edited `Refl` before
kernel replay, as clean checking did. This exercises both early/middle
rejoining and true readers against current real workspaces, beyond linked-AST
wrapper edits.

### Composed early, middle and late edits

The earlier position probe checked early and midpoint edits independently,
restoring the baseline after each one. A new `composed_positions` probe instead
keeps three redundant-block edits active at once, at the first definition and
roughly one-third and two-thirds through the linked program. After every
cumulative edit it runs clean elaboration, compares the complete pre-replay
state and read sets, and checks against independent full kernel replay; then it
reverses all edits and repeats those oracles. One sequential run on each real
project produced:

| Project | Edited headers | Reused after each cumulative edit | Reverse reuse | Replayed each pass |
|---|---|---|---:|---:|
| RationalRing | 1, 159, 321 | 477/478 each | 475/478 | 478 |
| naktam-pkgs | 1, 471, 943 | 1,414/1,415 each | 1,412/1,415 | 1,415 |

Reversing all three edits at once rechecks exactly the three changed headers.
On naktam-pkgs this composes two rebase intervals in one check; the forward
edits each start from the preceding snapshot. This is not a timing benchmark.

### How much suffix matching is repeated?

The edit probe now counts headers visited by `Snapshot::matching`, including the
first header that fails the read/type test. This checks a possible quadratic
cost when `Reads` re-elaborates several dependent readers. On the tool-order
edit in naktam-pkgs, three readers are invalidated: `Reads` reused 1,354 of
1,415 headers and examined 1,415 candidate headers across all matching calls.
On RationalRing's changed `one`, six readers are invalidated: it reused 471
of 478 and examined 478. The `Equal` controls examined 141 and 402 headers, respectively, because they
stop at the changed declaration. The cursor only moves forward: when a
candidate fails a read/type or source match, that header is elaborated and the
next scan begins after it. Thus a header is examined at most once across
matching calls, and both `Reads` samples visited exactly the full linked
header range, despite rechecking six or three readers. There is no suffix-rescan
amplification to optimize here. I am not adding a reader index: it would add
snapshot state without addressing a measured cost. The counter is test-only diagnostic data, not part of reuse eligibility.

Three fresh sequential repetitions of each dependency-body probe on the current
build gave stable paired warm timings (milliseconds; each invocation runs
`Equal` then `Reads`, and both paths retain the clean-check and replay oracles):

| Edit | Policy | Reuse | Matching candidates examined | Median elapsed |
|---|---|---:|---:|---:|
| naktam-pkgs tool order | `Equal` | 140/1,415 | 141 | 966 |
| naktam-pkgs tool order | `Reads` | 1,354/1,415 | 1,415 | 561 |
| RationalRing `one` body | `Equal` | 401/478 | 402 | 632 |
| RationalRing `one` body | `Reads` | 471/478 | 478 | 314 |

The same reuse and candidate counts occurred in all three repetitions. The
large warm-check reductions persist on both projects, but these test-process
timings still include instrumentation and are not CLI speedup claims. They do
confirm that dependency-aware rejoining—not shortening the matching scan—is
the useful optimization on these representative edits.

After adding the matching-candidate invariant, the entire locked release
workspace suite was run sequentially with one Cargo build job, one Rust test
thread, a 6 GiB cgroup ceiling, and a 900-second timeout. All workspace unit,
integration and doc tests completed successfully; the scope peak was
509,177,856 bytes. Ignored probes are opt-in and are not included in this
workspace result.

### Capture-check order for dependent substitution

Capture is possible only if the target occurs free in the body **and** the
binder occurs free in the replacement. For compound replacements, check the
body first. This is not a new prescan of every substitution: it short-circuits
an existing check when crossing a binder. Both borrowed and owned substitution
use the same predicate, including when instantiating dependent applications.

**Correction:** `1c10417` inadvertently evaluated both predicates in production
by assigning them to separate locals before computing `target && binder`. The
counts below described possible short-circuit orders, not what that binary did.
The fix restores `body.free(id) && value.free(i)`. The `phases` probe now
collects both scans in a separate untimed `capture_census` replay and compares
its executable with the initial check. Neither the production decision nor the
plain or timed replay uses the counted traversal to decide capture.

| Replay | Compound capture checks | Target occurs in body | Binder ID occurs in value | Current-order nodes: body + needed values | Reversed-order nodes: all values |
|---|---:|---:|---:|---:|---:|
| naktam-pkgs | 52,531 | 16,454 | 0 | 378,282 + 343,453 = 721,735 | 2,989,269 |
| RationalRing | 105,789 | 10,899 | 0 | 377,095 + 275,104 = 652,199 | 11,927,400 |

These totals cover replay and export. The eager version visited both the body
and all replacement nodes. The fix avoids 2,645,816 replacement-node visits
on naktam-pkgs and 11,652,296 on RationalRing. Neither sample had a binder
collision; open terms can still require renaming. A kernel regression counts
actual replacement scans for a 4,096-element argument with and without an
occurrence. A separate application test checks both the census and rejection
of an ill-typed unused argument.

Fresh production `check --reduced` medians in milliseconds, seven alternating
pairs per comparison with
`--library Mathlib=../naktam-mathlib`. The baseline was `560c188`; the first
comparison isolates short-circuiting, and the second includes the preflight
correction below. The respective release binary SHA-256 prefixes were
`298238a8da26`, `11f2de488221` and `40fdfa40c7f3`. Output hashes agreed
throughout.

| Source | Baseline → capture fix only | Baseline → both fixes |
|---|---:|---:|
| `tests/transport.nk` | 71 → 71 | 71 → 70 |
| RationalRing | 940 → 799 | 942 → 794 |
| naktam-pkgs | 996 → 974 | 983 → 966 |

RationalRing improved in every pair. The smaller changes on the other inputs
are not evidence of a general speedup. This recovers a profiling regression,
not a comparison against the compiler before `1c10417`.

### Rebase cost on cumulative early, middle and late edits

The composed-edit probe now reports test-only `Rebase` work during each
`Session::check_with`: count of interval extensions, binder/local-ID lookups,
actual binary-search probes, nodes copied/renamed, and elapsed time inside
`Rebase::term`. These measurements include the clean-state/replay oracle only
outside `check_with`. Three sequential naktam-pkgs runs repeated the same
structural counts for every forward edit. Across edits at positions 1, 471 and
943, each incremental call took 293–331 ms. The first edit had no fresh-ID
interval; the second and third had one each. Translation copied 2,784 terms in
each pass and spent 9.1–10.6 ms inside `term` (about 3–3.6% of the measured
call). On passes with an interval there were 8,322–17,713 ID-map lookups and
8,285–17,682 binary search probes. The reverse pass composed **two** intervals,
copied the same 2,784 terms, and took 12.5 ms inside term translation in one run.

Across three RationalRing runs, edits at positions 1, 159 and 321 took
177–196 ms each. Only the middle edit and the one-shot reverse needed an
interval: 736 terms were translated, 8,129 IDs looked up and 8,125 probes
made. Term translation took 1.1–1.9 ms. Each cumulative edit still rejoined
at 477/478 headers; reverse reused 475/478. All boundaries passed clean
elaboration and independent full replay. The translation share is too small
to justify a new ID-map or term-storage representation; the next performance
work should target the remaining elaboration/replay cost, not rebase lookup.
These are instrumented test-process times, not CLI speedup claims.

### Fuse definition closure and residual-recursion scans

Kernel declaration preflight used to traverse every definition body once for
`closed()` and again for `references_global(name)`. The new
`closed_references_global(name)` uses the existing logical walk to return both
facts in one pass. `bdc048f` delayed the open-body diagnostic; the corrected
version rejects an open body **before** type formation and reports recursion
**after** type formation and signature conversion. A mutation test checks both
orders on multiply invalid submissions. The core differential test covers
open and malformed terms, including an invalid child after a hit, and the
saturated `=` and `#subst` heads encoded as logical opcodes.

In the original fusion experiment, the naktam-pkgs three-run median for the
test-support replay's `preflight` clock fell from 10.985 ms to 10.390 ms
(5.4%); RationalRing fell from 3.242 ms to 3.121 ms (3.7%). These are small
inclusive phase samples, not a wall-time claim. Five alternating fresh CLI
`check --reduced` pairs, rebuilt from the same source except for the initial
fusion, had unchanged stdout/stderr hashes and gave these medians:

| Source | Before | After | Ratio |
|---|---:|---:|---:|
| `tests/transport.nk` | 71 ms | 71 ms | 1.00x |
| RationalRing | 936 ms | 938 ms | 1.00x |
| naktam-pkgs | 977 ms | 984 ms | 0.99x |

There is no measurable end-to-end speedup in this sample; the small structural
pass reduction is retained as a bounded traversal improvement, not as a
compiler-speedup claim. Both pre- and post-change proposals passed all current
real-project clean-elaboration and independent-replay comparisons, including
cumulative edits at early, middle and late headers and their reversal.

### Shape of remaining normalization work

To choose another target rather than guess, the `phases` probe now attributes
outermost normalization time to its input constructor and, for application
roots, counts/time-buckets by visible named head. This is test-only metadata;
it stores names and counters, not terms, and does not change reduction. These
historical samples include the eager capture scans corrected above. The root
totals combine replay **and export**. On naktam-pkgs, about 76 ms of 98 ms
started at an application root; product roots accounted for about 15 ms and
constants about 6.5 ms. Among application roots, `Std.Toolchain.Kit` accounted
for about 15 ms across 38 calls, `Member` about 8.4 ms across 285, `#product.Row`
about 7.8 ms across 708, and `Requires` about 7.7 ms across 34. On RationalRing,
application roots accounted for about 148 ms of 157 ms; the largest groups
were `Mathlib.Algebra.Laws.CommMonoid` (27.4 ms/9 calls), equality (19.6 ms/330),
`#product.Row` (16.5 ms/230), `Associative` (14.1 ms/4), and `CommRing`
(13.6 ms/4). The high-cost groups are type/record applications, not ordinary
constant or atom normalization. No rule can safely skip their full checking or
replay; a subsequent experiment should characterize repeated subterm/alias
work inside those groups while preserving fuel and conversion results.

The head census also counts all reduction visits nested under each normalization
root. `Std.Toolchain.Kit` in naktam-pkgs accounts for 27,258 visits across 38
roots (about 717 visits each); `Requires` accounts for 25,469 across 34.
`Member` is lower per call (22,866 / 285), while `#product.Row` has the largest
aggregate (39,327 / 708). In RationalRing, the nine `CommMonoid` roots account
for 55,842 visits, equality for 82,329 across 330 roots, and `#product.Row`
for 39,944 across 230. The high per-call library aliases point to recursive
normalization of large dependent type interfaces; rows and equality contribute
many smaller normalizations. This is still attribution, not proof of repeated
identical subterms. Caching or changing reduction fuel based on these counts
would be unsound without preserving reads and exact consumed budget, so no
such optimization was added.

### Reuse across independently resolved package revisions

`kernel::incremental::series` accepts `CENSUS_SERIES`, an ordered path list
of entry files (colon-separated on Linux). For example, from `naktam-lang`
with two prepared checkouts:

```sh
nix develop --offline -c env CENSUS_SERIES="$PWD/old/main.nk:$PWD/new/main.nk" \
  cargo test --locked --release -j1 -p naktam-verify --lib \
  kernel::incremental::series -- --ignored --exact --nocapture --test-threads=1
```

For each entry, `load_us` includes offline package resolution, reading the
entry and imports, parsing for discovery and binding symbolic inputs in a
**new** database. `link_us` covers linking. `check_us` covers the instrumented
`Session::check`, including independent replay for successful proposals,
not the subsequent `agrees` comparisons with clean elaboration and replay.
A diagnostic is a valid sample if both checkers agree. Missing files, stale
locks and link errors stop the probe before checking. Nothing here enables
cross-process caching or changes production replay.

The `naktam-pkgs/tests/package_scale.py --incremental` client constructs eight
revisions with temporary Git repositories and disconnects the remotes. With
16 groups of 64 sites the base had 1,599 headers. A private policy body edit
reused all but `Group0.Site0.select` even though the new commit changed the
checkout paths for the whole group. Splitting off another commit with the
same `Member` declarations failed elaboration exactly as on a clean check;
repairing the pin was an exact hit on the last successful program.

The last three revisions coordinate all pins. First, `Gzip` takes an artifact
handle rather than a typed file path. The reader and path projection change
with it. The previous session implementation (`dabada9`) reused just 126
headers. Tracking constructor types initially raised reuse to 1,572. The
probe prints `rechecked STEP POSITION NAME` for each individually
re-elaborated header; `suffix` counts the remaining fallback. Of those 27 rechecked
headers, 24 were unrelated `Std` definitions whose lowering checks copied
the whole type map. Recording the actual lookups instead raised reuse to
**1,596**. The client now requires exactly three rechecks:
`Data.Member.Member`, `Data.Member.reader` and `Data.Member.path`.

Next, renaming `Gzip` to `Packed` used to stop reuse at the family. With
layout and membership tracking this now rechecks exactly the same three
headers as the payload edit. Adding a second constructor (`branch`) still
stops reuse: 126 headers reused and the entire remaining suffix of 1,473
checked again. Each successful step replayed all 1,599 headers.

Five alternating pairs of release probes used the same three disconnected
entries in `CENSUS_SERIES`: `repaired` as a cold seed, `payload`, then
`contract`. Median `check_us` converted to milliseconds:

| Step | `dabada9` | Track constructor types |
| --- | ---: | ---: |
| Cold seed | 316.7 | 319.4 |
| Same constructor, different payload | 296.1 | 202.1 |
| Renamed constructor | 278.4 | 276.1 |

A second set of five alternating pairs isolated the lowering check, using
the same edit sequence and constructor tracking on both sides:

| Step | Count the whole copy | Count lookups only |
| --- | ---: | ---: |
| Cold seed | 318.7 | 316.0 |
| Same constructor, different payload | 204.3 | 118.0 |
| Renamed constructor | 278.9 | 279.2 |

The payload edit improved in every pair in both experiments. A third set
of five alternating pairs compared the single-rename rule with `86ac87b`,
including the new branch-count control:

| Step | `86ac87b` | Track layout and membership reads |
| --- | ---: | ---: |
| Cold seed | 316.4 | 320.1 |
| Same constructor, different payload | 118.6 | 118.7 |
| Renamed constructor | 279.9 | 107.7 |
| Added constructor | 279.5 | 281.7 |

The rename improved in every pair. These are in-process test timings in
milliseconds, not CLI timings or a claim of faster checks for arbitrary
family edits.

### Discovering many small modules

The cost of building a fresh source map is separate from session reuse.
[Workspace::load](../crates/db/src/project.rs) previously cloned the growing
map of paths and Salsa inputs for each newly discovered module. Discovery
now clones it on the first membership change only, looks up queued imports
in the pending map and publishes the map once. Parsing reads the individual
source, so newly discovered imports can themselves import further modules
before publication. Previously known files keep their handles; open editor
buffers still win over disk. The diamond regression covers a changed branch,
a missing open leaf, adding and dropping paths in one refresh, and recovery.

Five alternating pairs of fresh release `check --reduced` processes
gave these median wall times (ms). The two builds
used the same package review changes on `06bc15c`, before and after batching
(SHA-256 prefixes `3aeb89949215` and `d68c4695cd19`). For each catalog the
same two executables checked the same resolved base entry, using 16 mirror
repositories, widths 16, 64 and 128, and symbolic feed and tools manifests.
Output hashes matched. These are whole CLI times, not estimates of checking
work saved by incremental elaboration.

| Input | Before | Batched |
| --- | ---: | ---: |
| `tests/transport.nk` | 70 | 70 |
| 256 sites | 293 | 292 |
| 1,024 sites | 440 | 417 |
| 2,048 sites | 676 | 590 |
