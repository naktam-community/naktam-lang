import Naktam.Inductive

namespace Naktam.Lists
open Data

/-- The compact recursor walks from the right, rebuilding exactly the
    suffix passed to the next handler. -/
theorem loop_rec (step : α → List α → β → β) (z : β) (xs : List α) :
    xs.reverse.foldl (fun (p : List α × β) x => (x :: p.1, step x p.1 p.2)) ([], z) =
      (xs, List.rec (motive := fun _ => β) z step xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.reverse_cons, List.foldl_append, ih]; rfl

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

/-- Results compiled from the four constructor equations. The last one
    specifies where to stop when a common-prefix test fails. -/
structure Plan where
  bothEmpty : Bool
  leftEmpty : Bool
  rightEmpty : Bool
  mismatch : Bool

def equality : Plan := ⟨true, false, false, false⟩

def Plan.finish (p : Plan) (x y : Nat) : Bool :=
  match compare x y with
  | .lt => p.leftEmpty
  | .eq => p.bothEmpty
  | .gt => p.rightEmpty

private theorem compare_succ (x y : Nat) : compare (x+1) (y+1) = compare x y := by
  change compareOfLessAndEq _ _ = compareOfLessAndEq _ _
  simp only [compareOfLessAndEq, Nat.add_lt_add_iff_right, Nat.add_right_cancel_iff]

/-- An undecided head test blocks before any length decision. -/
def scan (p : Plan) (cmp : α → α → Option Bool) : List α → List α → Option Bool
  | [], [] => some p.bothEmpty
  | [], _ :: _ => some p.leftEmpty
  | _ :: _, [] => some p.rightEmpty
  | x :: xs, y :: ys => do
    if ← cmp x y then scan p cmp xs ys else return p.mismatch

def pairs (cmp : α → α → Option Bool) := scan equality cmp

def loop (cmp : α → α → Option Bool) (finish mismatch : Bool) : List (α × α) → Option Bool
  | [] => some finish
  | (x, y) :: rest => do
    if ← cmp x y then loop cmp finish mismatch rest else return mismatch

structure Contract (p : Plan) (cmp : α → α → Option Bool)
    (worker : List α → List α → Option Bool) : Prop where
  bothEmpty : worker [] [] = some p.bothEmpty
  leftEmpty : ∀ y ys, worker [] (y :: ys) = some p.leftEmpty
  rightEmpty : ∀ x xs, worker (x :: xs) [] = some p.rightEmpty
  bothCons : ∀ x xs y ys, worker (x :: xs) (y :: ys) = (do
    if ← cmp x y then worker xs ys else return p.mismatch)

theorem loop_of_contract {p : Plan} {cmp : α → α → Option Bool}
    {worker : List α → List α → Option Bool} (h : Contract p cmp worker) (xs ys : List α) :
    loop cmp (p.finish xs.length ys.length) p.mismatch (xs.zip ys) = worker xs ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact h.bothEmpty.symm
    | cons y ys => exact (h.leftEmpty y ys).symm
  | cons x xs ih =>
    cases ys with
    | nil => exact (h.rightEmpty x xs).symm
    | cons y ys =>
      rw [List.zip_cons_cons, loop, h.bothCons, ← ih]
      simp only [Plan.finish, List.length_cons, compare_succ]

theorem scan_contract (p : Plan) (cmp : α → α → Option Bool) : Contract p cmp (scan p cmp) :=
  ⟨rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ => rfl⟩

@[simp] private theorem equality_finish (n m : Nat) : equality.finish n m = (n == m) := by
  induction n generalizing m <;> cases m <;> try rfl
  case succ.succ ih m =>
    unfold Plan.finish at *
    rw [compare_succ]
    exact ih m

theorem loop_correct (cmp : α → α → Option Bool) (xs ys : List α) :
    loop cmp (xs.length == ys.length) false (xs.zip ys) = pairs cmp xs ys := by
  rw [← equality_finish]
  exact loop_of_contract (scan_contract equality cmp) xs ys

/-- Any terminal table admits a length-only pass when the callback always
    continues. The callback's syntax does not matter. -/
theorem length_of_contract {p : Plan} {cmp : α → α → Option Bool}
    {worker : List α → List α → Option Bool} (h : Contract p cmp worker)
    (yes : ∀ x y, cmp x y = some true) (xs ys : List α) :
    worker xs ys = some (p.finish xs.length ys.length) := by
  rw [← loop_of_contract h]
  generalize xs.zip ys = zs
  induction zs with
  | nil => rfl
  | cons pair zs ih =>
    cases pair
    rw [loop, yes]
    exact ih

def sameLength (xs ys : List α) := pairs (fun _ _ => some true) xs ys

theorem length_pass (xs ys : List α) :
    sameLength xs ys = some (xs.length == ys.length) := by
  rw [← equality_finish]
  exact length_of_contract
    (scan_contract equality (fun _ _ => some true)) (fun _ _ => rfl) xs ys

/-- Only the wrapper can skip a stuck common prefix on unequal lengths. -/
def guarded (cmp : α → α → Option Bool) (xs ys : List α) : Option Bool := do
  if ← sameLength xs ys then pairs cmp xs ys else return false

theorem guarded_correct (cmp : α → α → Option Bool) (xs ys : List α) :
    guarded cmp xs ys = (if xs.length == ys.length then loop cmp true false (xs.zip ys) else some false) := by
  unfold guarded
  rw [length_pass, ← loop_correct]
  cases xs.length == ys.length <;> rfl

end Naktam.Lists

namespace Naktam.Lists

/-- Plain text comparison observes two prefixes, not normalized Unicode. -/
def textEq (x y : List Char) : Bool := x.isPrefixOf y && y.isPrefixOf x

theorem textEq_correct (x y : List Char) : textEq x y = true ↔ x = y := by
  simp only [textEq, Bool.and_eq_true, List.isPrefixOf_iff_prefix]
  constructor
  · exact fun ⟨h, g⟩ => h.eq_of_length_le g.length_le
  · rintro rfl; simp

end Naktam.Lists
