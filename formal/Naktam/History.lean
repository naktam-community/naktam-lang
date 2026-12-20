import Naktam.Inductive

namespace Naktam.Data

/-- History keys count recursive children only. Translate to the field
    positions used by `childAt`, skipping even interleaved payloads. -/
def slot : Args → Nat → Nat
  | .nil, _ => 0
  | .plain _ rest, i => slot rest i + 1
  | .child _ _, 0 => 0
  | .child _ rest, i+1 => slot rest i + 1

def follow : Value → List Nat → Option Value
  | v, [] => some v
  | .node _ args, i :: path => (childAt args (slot args i)).bind (fun x => follow x path)

abbrev Table (α : Type) := List Nat → Option α
abbrev Handler (α : Type) := Nat → Args → (Nat → Table α) → α

/-- Read an immediate child's table in the eliminator's handler. -/
def below (args : Args) (ih : ∀ i v, childAt args i = some v → Table α) (i : Nat) : Table α :=
  match e : childAt args (slot args i) with
  | some v => ih _ v e
  | none => fun _ => none

theorem below_child (ih : ∀ j x, childAt args j = some x → Table α)
    (e : childAt args (slot args i) = some v) : below args ih i = ih _ v e := by
  unfold below
  split
  · next x h => cases Option.some.inj (h.symm.trans e); rfl
  · next h => cases h.symm.trans e

/-- The empty key is the result at this node. A nonempty key projects a
    suffix from one IH. The default makes even an absent child total;
    a successful pattern can never select it. -/
def pack (keys : List (List Nat)) (here : α) (next : Nat → Table α) : Table α := fun path =>
  if path ∈ keys then some (match path with
    | [] => here
    | i :: tail => (next i tail).getD here)
  else none

def history (keys : List (List Nat)) (step : Handler α) (v : Value) (h : Valid d v) : Table α :=
  eliminate (P := fun _ => Table α) (fun tag args _ ih =>
    let next := below args ih
    pack keys (step tag args next) next) v h

/-- Every requested path that actually matched retrieves the same result
    as starting the eliminator on the descendant itself. No condition on
    the handler, branching factor, or the number of plain slots is needed. -/
theorem history_read (step : Handler α) (closed : ∀ i tail, i :: tail ∈ keys → tail ∈ keys)
    (key : path ∈ keys) (h : Valid d v) (hit : follow v path = some w) :
    ∃ (hw : Valid d w) (result : α), history keys step v h path = some result ∧
      history keys step w hw [] = some result := by
  induction path generalizing v with
  | nil =>
    simp [follow] at hit
    subst w
    refine ⟨h, ?_⟩
    cases v
    unfold history
    rw [eliminate.eq_1]
    simp [pack, key]
  | cons i tail ih =>
    cases v with
    | node tag args =>
      obtain ⟨x, edge, rest⟩ := Option.bind_eq_some_iff.mp hit
      have hx := (structural (i := slot args i) (path := []) h (v := x)
        (by simp [descend,edge])).1
      obtain ⟨hw, result, eq, last⟩ := ih (closed i tail key) hx rest
      refine ⟨hw,result,?_,last⟩
      unfold history at eq ⊢
      rw [eliminate.eq_1]
      simp [pack, key, below_child _ edge, eq]

/-- A fixed finite history is compiled into nested Nat handlers, with Nat
    as the default type when the query runs past the end. -/
def selectType : List Term → Nat → Term
  | [], _ => .nat
  | x :: _, 0 => x
  | _ :: rest, i+1 => selectType rest i

/-- `history.nk` takes two suspended arguments to avoid evaluating a
    descendant slot when the current result is requested. -/
def pushType (first rest : Nat → Term) : Nat → Term
  | 0 => first 0
  | n+1 => rest n

def compileTypes (xs : List (Nat → Term)) : Nat → Term :=
  xs.foldr pushType (fun _ => .nat)

theorem compileTypes_select (xs : List (Nat → Term)) (i : Nat) :
    compileTypes xs i = selectType (xs.map (fun f => f 0)) i := by
  induction xs generalizing i with
  | nil => rfl
  | cons f xs ih => cases i with
    | zero => rfl
    | succ i => exact ih i

theorem selectType_lookup (xs : List Term) (i : Nat) :
    selectType xs i = xs[i]?.getD .nat := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih => cases i with
    | zero => rfl
    | succ i => exact ih i

/-- On matched paths the integer slot selects precisely the descendant's
    root. This does not require all paths to exist at every constructor. -/
theorem selectType_history (step : Handler Term)
    (closed : ∀ i tail, i :: tail ∈ keys → tail ∈ keys)
    (slotKey : keys[i]? = some path) (h : Valid d v) (hit : follow v path = some w) :
    ∃ hw : Valid d w, history keys step w hw [] = some (selectType
      (keys.map fun p => (history keys step v h p).getD .nat) i) := by
  obtain ⟨hw, result, eq, root⟩ := history_read step closed (List.mem_of_getElem? slotKey) h hit
  refine ⟨hw, ?_⟩
  simp [selectType_lookup, List.getElem?_map, slotKey, eq, root]

/-- Total selector used in the type of a field. On a missing edge, stop
    at the current node, even when more ordinals remain. -/
def focus : Value → List Nat → Value
  | v, [] => v
  | .node tag args, i :: tail =>
    match childAt args (slot args i) with
    | some x => focus x tail
    | none => .node tag args

namespace Dependent

/-- Only requested keys have fields. Each field lives in its own fiber. -/
abbrev Table (keys : List (List Nat)) (P : Value → Type) (v : Value) :=
  ∀ path, path ∈ keys → P (focus v path)

abbrev Children (keys : List (List Nat)) (P : Value → Type) (args : Args) :=
  ∀ j x, childAt args j = some x → Table keys P x

abbrev Handler (keys : List (List Nat)) (P : Value → Type) :=
  ∀ tag args, Children keys P args → P (.node tag args)

variable {keys : List (List Nat)} {P : Value → Type}

def pack (closed : ∀ i tail, i :: tail ∈ keys → tail ∈ keys)
    (step : Handler keys P) (tag : Nat) (args : Args) (ih : Children keys P args) :
    Table keys P (.node tag args) := by
  intro path key
  cases path with
  | nil => exact step tag args ih
  | cons i tail =>
    exact match edge : childAt args (slot args i) with
    | some x => cast (by simp [focus, edge]) (ih _ x edge tail (closed i tail key))
    | none => cast (by simp [focus, edge]) (step tag args ih)

def history (closed : ∀ i tail, i :: tail ∈ keys → tail ∈ keys)
    (step : Handler keys P) (v : Value) (h : Valid d v) : Table keys P v :=
  eliminate (P := Table keys P) (fun tag args _ ih => pack closed step tag args ih) v h

/-- Equality of dependent pairs compares both the selected node and the
    value of its field, without assuming the motive is constant. -/
theorem history_read (closed : ∀ i tail, i :: tail ∈ keys → tail ∈ keys)
    (step : Handler keys P) (key : path ∈ keys) (h : Valid d v) (hit : follow v path = some w) :
    ∃ (hw : Valid d w) (empty : [] ∈ keys),
      (⟨focus v path, history closed step v h path key⟩ : Sigma P) =
        ⟨w, history closed step w hw [] empty⟩ := by
  induction path generalizing v with
  | nil =>
    simp [follow] at hit
    subst w
    exact ⟨h, key, rfl⟩
  | cons i tail ih =>
    cases v with
    | node tag args =>
      obtain ⟨x, edge, rest⟩ := Option.bind_eq_some_iff.mp hit
      have hx := (structural (i := slot args i) (path := []) h (v := x)
        (by simp [descend,edge])).1
      obtain ⟨hw, empty, eq⟩ := ih (closed i tail key) hx rest
      refine ⟨hw, empty, ?_⟩
      rw [← eq]
      unfold history
      rw [eliminate.eq_1]
      unfold pack
      dsimp only
      split
      · next y e =>
          cases Option.some.inj (edge.symm.trans e)
          exact Sigma.ext (by simp [focus, edge]) (cast_heq _ _)
      · next e => cases edge.symm.trans e

end Dependent

namespace ProofHistory

/-- The record itself lives in Type, but an induction hypothesis offers
    access to it only to prove a proposition. -/
def Hidden (T : Type) : Prop := ∀ P : Prop, (T → P) → P

theorem hide {A : Type} (x : A) : Hidden A := fun _ k => k x

theorem bind {A B : Type} (h : Hidden A) (f : A → Hidden B) : Hidden B :=
  fun p k => h p (fun x => f x p k)

/-- Unpack the finitely many child records inside a single continuation.
    Plain arguments contribute no induction hypotheses. -/
theorem gather {T : Value → Type} (args : Args)
    (ih : ∀ i v, childAt args i = some v → Hidden (T v)) :
    Hidden (∀ i v, childAt args i = some v → T v) := by
  intro P k
  cases args with
  | nil => exact k fun i v h => by simp [childAt] at h
  | plain _ rest =>
    apply gather (T := T) rest (fun i v h => ih (i+1) v h) P
    intro tail
    apply k
    intro i v h
    cases i with
    | zero => contradiction
    | succ i => exact tail i v h
  | child x rest =>
    apply ih 0 x rfl P
    intro head
    apply gather (T := T) rest (fun i v h => ih (i+1) v h) P
    intro tail
    apply k
    intro i v h
    cases i with
    | zero => simp [childAt] at h; subst v; exact head
    | succ i => exact tail i v h
termination_by structural args

/-- The proof history translation requires no elimination from Prop to
    Type. `read` projects the empty key in the final continuation. -/
theorem induction {T : Value → Type} {P : Value → Prop}
    (pack : ∀ tag args, Valid d (.node tag args) →
      (∀ i v, childAt args i = some v → T v) → T (.node tag args))
    (read : ∀ v, T v → P v) (v : Value) (h : Valid d v) : P v := by
  apply eliminate (P := fun x => Hidden (T x)) _ v h (P v) (read v)
  intro tag args valid ih
  exact bind (gather args ih) (fun tables => hide (pack tag args valid tables))

end ProofHistory
end Naktam.Data
