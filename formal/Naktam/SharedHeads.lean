import Naktam.Canonical

namespace Naktam.SharedHeads
open Canonical

/-- Logical contents of a table of immutable heads. A fresh index models
    detachment; `read` does not model Rust addresses or allocation. -/
def detach (read : Nat → Term) (fresh : Nat) (value : Term) (i : Nat) : Term :=
  if i = fresh then value else read i

/-- Changing the head of one occurrence does not change any occurrence
    still using the old index, even under a different substitution. -/
theorem isolated (read : Nat → Term) (old fresh : Nat) (h : old ≠ fresh)
    (value : Term) (xs ys : List Term) (σ τ : Term.Sub) :
    let next := detach read fresh value
    (spine (next old) xs).sub σ = (spine (read old) xs).sub σ ∧
    (spine (next fresh) ys).sub τ = spine (value.sub τ) (ys.map (Term.sub τ)) := by
  simp [detach, h, spine_sub]

/-- Resolving two references to the same head does not make their spines
    or their substitutions interchangeable. Each occurrence is read and
    encoded with its own ordered arguments. -/
theorem occurrences (read : Nat → Term) (i : Nat) (xs ys : List Term)
    (σ τ : Term.Sub) :
    let f := read i
    decode (encode (.app ((spine f xs).sub σ) ((spine f ys).sub τ))) =
      some (.app (spine (f.sub σ) (xs.map (Term.sub σ)))
                 (spine (f.sub τ) (ys.map (Term.sub τ)))) := by
  simp only [roundtrip, spine_sub]

/-- Substitution of a distinct local or a constant can keep the head;
    the argument substitution is still required at every position. -/
theorem fixedHead (f : Term) (xs : List Term) (σ : Term.Sub) (h : fixed σ f) :
    (spine f xs).sub σ = spine f (xs.map (Term.sub σ)) := by
  rw [spine_sub, sub_fixed f σ h]

end Naktam.SharedHeads
