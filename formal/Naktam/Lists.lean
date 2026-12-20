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

/-- The four equations in pairs-steps.nk, independent of the implementation
    of the worker. A neutral head test must block the recursive call. -/
structure Contract (cmp : α → α → Option Bool) (worker : List α → List α → Option Bool) : Prop where
  bothEmpty : worker [] [] = some true
  leftEmpty : ∀ y ys, worker [] (y :: ys) = some false
  rightEmpty : ∀ x xs, worker (x :: xs) [] = some false
  bothCons : ∀ x xs y ys, worker (x :: xs) (y :: ys) = (do
    if ← cmp x y then worker xs ys else return false)

theorem loop_of_contract {cmp : α → α → Option Bool} {worker : List α → List α → Option Bool}
    (h : Contract cmp worker) (xs ys : List α) :
    loop cmp (xs.length == ys.length) (xs.zip ys) = worker xs ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact h.bothEmpty.symm
    | cons y ys => exact (h.leftEmpty y ys).symm
  | cons x xs ih =>
    cases ys with
    | nil => exact (h.rightEmpty x xs).symm
    | cons y ys =>
      simp only [List.zip_cons_cons, loop, h.bothCons, ← ih]
      rfl

theorem pairs_contract (cmp : α → α → Option Bool) : Contract cmp (pairs cmp) :=
  ⟨rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ => rfl⟩

theorem loop_correct (cmp : α → α → Option Bool) (xs ys : List α) :
    loop cmp (xs.length == ys.length) (xs.zip ys) = pairs cmp xs ys :=
  loop_of_contract (pairs_contract cmp) xs ys

/-- Only the result on arbitrary arguments matters, not the syntax of the
    callback used to specialize the worker. -/
theorem length_of_contract {cmp : α → α → Option Bool} {worker : List α → List α → Option Bool}
    (h : Contract cmp worker) (yes : ∀ x y, cmp x y = some true) (xs ys : List α) :
    worker xs ys = some (xs.length == ys.length) := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact h.bothEmpty
    | cons y ys => exact h.leftEmpty y ys
  | cons x xs ih =>
    cases ys with
    | nil => exact h.rightEmpty x xs
    | cons y ys =>
      rw [h.bothCons, yes]
      exact ih ys

def sameLength (xs ys : List α) := pairs (fun _ _ => some true) xs ys

theorem length_pass (xs ys : List α) :
    sameLength xs ys = some (xs.length == ys.length) :=
  length_of_contract (pairs_contract (fun _ _ => some true)) (fun _ _ => rfl) xs ys

/-- Only the wrapper can skip a stuck common prefix on unequal lengths. -/
def guarded (cmp : α → α → Option Bool) (xs ys : List α) : Option Bool := do
  if ← sameLength xs ys then pairs cmp xs ys else return false

theorem guarded_correct (cmp : α → α → Option Bool) (xs ys : List α) :
    guarded cmp xs ys = (if xs.length == ys.length then loop cmp true (xs.zip ys) else some false) := by
  unfold guarded
  rw [length_pass, ← loop_correct]
  cases xs.length == ys.length <;> rfl

end Naktam.Lists
