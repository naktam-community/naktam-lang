import Naktam.Inductive

namespace Naktam.Lists
open Data

/-- After specializing List to an element type, the two constructors have
    no fields and two explicit fields respectively. -/
def decl (a : Term) : Decl := [[], [(.explicit,a),(.explicit,.var 0)]]

def expand : List Term → Value
  | [] => .node 0 .nil
  | x :: xs => .node 1 (.plain x (.child (expand xs) .nil))

theorem valid (ha : HasType empty a (.sort .type))
    (h : ∀ x ∈ xs, HasType empty x a) : Valid (decl a) (expand xs) := by
  induction xs with
  | nil => exact .node rfl .nil
  | cons x xs ih =>
    have tail := ih (fun t ht => h t (List.mem_cons_of_mem _ ht))
    exact .node rfl (.plain ⟨_,ha,by decide⟩ (by decide) (h x (by simp)) (.child tail .nil))

/-- Evaluate a destructor on the expanded tree using the generic eliminator,
    not a second recursion on the compact list. -/
def fold {α : Type} (step : Term → α → α) (z : α) {v : Value} (h : Valid (decl a) v) : α :=
  Data.fold (fun tag args =>
    match tag,args with
    | 1, [.inl x, .inr ih] => step x ih
    | _, _ => z) v h

theorem fold_correct {α : Type} (step : Term → α → α) (z : α)
    (ha : HasType empty a (.sort .type)) (h : ∀ x ∈ xs, HasType empty x a) :
    fold step z (valid ha h) = xs.foldr step z := by
  induction xs with
  | nil => unfold fold; simp only [expand]; erw [Data.fold_node]; rfl
  | cons x xs ih =>
    have ht := ih (fun t p => h t (List.mem_cons_of_mem _ p))
    unfold fold at *
    simp only [expand]
    erw [Data.fold_node, List.foldr_cons, ← ht]
    rfl

end Naktam.Lists

namespace Naktam.Lists

/-- The list comparison worker. `none` is a stuck comparison; testing
    lengths first is *not* a valid shortcut for this worker in general. -/
def pairs (cmp : α → α → Option Bool) : List α → List α → Option Bool
  | [], [] => some true
  | [], _ :: _ | _ :: _, [] => some false
  | x :: xs, y :: ys => do
    if ← cmp x y then pairs cmp xs ys else return false

/-- An iterator over the common prefix, followed by a length decision. -/
def loop (cmp : α → α → Option Bool) (sameLength : Bool) : List (α × α) → Option Bool
  | [] => some sameLength
  | (x, y) :: rest => do
    if ← cmp x y then loop cmp sameLength rest else return false

theorem loop_correct (cmp : α → α → Option Bool) (xs ys : List α) :
    loop cmp (xs.length == ys.length) (xs.zip ys) = pairs cmp xs ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> rfl
  | cons x xs ih =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      simp only [List.zip_cons_cons, loop, pairs, ← ih]
      rfl

theorem length_pass (xs ys : List α) :
    pairs (fun _ _ => some true) xs ys = some (xs.length == ys.length) := by
  induction xs generalizing ys with
  | nil => cases ys <;> rfl
  | cons x xs ih =>
    cases ys with
    | nil => rfl
    | cons y ys => exact ih ys

end Naktam.Lists
