namespace Naktam.CheckExport

/-- Abstract syntax for the failure condition only. Pair encodes any collection
of children; erase groups the checked-but-discarded operands of transport. -/
inductive Tree where
  | atom | var | draft
  | pair (a b : Tree)
  | erase (operands payload : Tree)

open Tree

def clean : Tree → Bool
  | atom | var => true
  | draft => false
  | pair a b | erase a b => clean a && clean b

def materialize : Tree → Option Tree
  | atom => some atom
  | var => some var
  | draft => none
  | pair a b => do return pair (← materialize a) (← materialize b)
  | erase a b => do
    let _ ← materialize a
    materialize b

theorem success (t : Tree) : (materialize t).isSome = clean t := by
  induction t with
  | pair a b ha hb | erase a b ha hb =>
    simp only [materialize, clean, ← ha, ← hb]
    cases materialize a <;> cases materialize b <;> rfl
  | _ => rfl

def subst (v : Tree) : Tree → Tree
  | var => v
  | pair a b => pair (subst v a) (subst v b)
  | erase a b => erase (subst v a) (subst v b)
  | t => t

theorem subst_clean {v t : Tree} (hv : clean v) (ht : clean t) : clean (subst v t) := by
  induction t <;> simp_all [clean, subst]

/-- The source groups all admitted inputs. A result can read or select
subtrees, introduce ordinary syntax, rebuild, or substitute clean values. -/
inductive From (source : Tree) : Tree → Prop where
  | read : From source source
  | literal : From source atom
  | fresh : From source var
  | pairOf : From source a → From source b → From source (pair a b)
  | eraseOf : From source a → From source b → From source (erase a b)
  | left : From source (pair a b) → From source a
  | right : From source (pair a b) → From source b
  | operands : From source (erase a b) → From source a
  | payload : From source (erase a b) → From source b
  | replace : From source v → From source t → From source (subst v t)

theorem preserved {s t : Tree} (h : From s t) (hs : clean s) : clean t := by
  induction h with
  | replace _ _ hv ht => exact subst_clean hv ht
  | _ => simp_all [clean]

/-- When the sufficient test fails the original export decides, not the scan. -/
theorem validate {s t : Tree} (h : From s t) :
    (if clean s then true else (materialize t).isSome) = (materialize t).isSome := by
  split
  · next hs => rw [success, preserved h hs]
  · rfl

end Naktam.CheckExport
