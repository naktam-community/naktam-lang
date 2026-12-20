import Naktam.Checker
import Naktam.Rows

namespace Naktam.Data
open Term

/-- A non-indexed family after specialization of its parameters. The only
    free name permitted in a field type is the family itself (slot zero),
    and then only as the entire domain of an explicit field. -/
abbrev Field := Mode × Term
abbrev Decl := List (List Field)

def Positive (f : Field) :=
  (f = (.explicit, .var 0)) ∨ (f.1 ≠ .evidence ∧ Scoped 0 f.2 ∧ Rows.Small empty f.2)

def formed (fuel depth : Nat) (d : Decl) : Bool :=
  d.all fun fields => fields.all fun (m,a) =>
    (m == .explicit && a == .var 0) || (m != .evidence &&
      (check fuel depth empty a (.sort .type) || check fuel depth empty a (.sort .prop)))

theorem formation_sound (h : formed fuel depth d = true) (hc : fields ∈ d) (hf : f ∈ fields) :
    Positive f := by
  obtain ⟨m,a⟩ := f
  have p := List.all_eq_true.mp (List.all_eq_true.mp h _ hc) _ hf
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at p
  rcases p with ⟨rfl,rfl⟩ | ⟨hm,h|h⟩
  · exact .inl rfl
  · exact .inr ⟨hm,(check_closed h).1,_,check_sound h,by decide⟩
  · exact .inr ⟨hm,(check_closed h).1,_,check_sound h,by decide⟩

mutual
  inductive Value where
    | node (tag : Nat) (args : Args)
  inductive Args where
    | nil
    | plain (v : Term) (rest : Args)
    | child (v : Value) (rest : Args)
end

mutual
  inductive Valid (d : Decl) : Value → Prop where
    | node : d[tag]? = some fs → Fitted d args fs → Valid d (.node tag args)
  inductive Fitted (d : Decl) : Args → List Field → Prop where
    | nil : Fitted d .nil []
    | plain : Rows.Small empty a → m ≠ .evidence → HasType empty v a → Fitted d tail fs →
        Fitted d (.plain v tail) ((m,a) :: fs)
    | child : Valid d v → Fitted d tail fs →
        Fitted d (.child v tail) ((.explicit,.var 0) :: fs)
end

/- The declaration and the value are checked separately. No supplied
    recursive-slot metadata is used when decoding a constructor. -/
mutual
  def validate (c : Checker) (fuel : Nat) (d : Decl) (v : Value) : Option (PLift (Valid d v)) :=
    match v with
    | .node tag args =>
      match e : d[tag]? with
      | none => none
      | some fs => do
        let p ← validateArgs c fuel d args fs
        return ⟨.node e p.down⟩

  def validateArgs (c : Checker) (fuel : Nat) (d : Decl) (args : Args) (fs : List Field) :
      Option (PLift (Fitted d args fs)) :=
    match args, fs with
    | .nil, [] => some ⟨.nil⟩
    | .plain t rest, (m,a) :: tail => do
      let ⟨s,ha⟩ ← c.form fuel empty a
      if p : s ≠ .kind ∧ m ≠ .evidence then
        let ht ← c.check empty t a
        let q ← validateArgs c fuel d rest tail
        return ⟨.plain ⟨s,ha,p.1⟩ p.2 ht.down q.down⟩
      else none
    | .child t rest, (.explicit,.var 0) :: tail => do
      let ht ← validate c fuel d t
      let q ← validateArgs c fuel d rest tail
      return ⟨.child ht.down q.down⟩
    | _, _ => none
end

def accepts (fuel depth : Nat) (d : Decl) (v : Value) :=
  formed fuel depth d && (validate (checker fuel depth) fuel d v).isSome

theorem accepts_sound (h : accepts fuel depth d v = true) :
    (∀ fields ∈ d, ∀ f ∈ fields, Positive f) ∧ Valid d v := by
  obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨valid,_⟩ := Option.isSome_iff_exists.mp q
  exact ⟨fun _ hc _ hf => formation_sound p hc hf, valid.down⟩

/-- Only recursive slots produce a child. A plain payload, even if it looks
    like a constructor, cannot be followed by the recursion checker. -/
def childAt : Args → Nat → Option Value
  | .nil, _ | .plain _ _, 0 => none
  | .child v _, 0 => some v
  | .child _ rest, i+1 | .plain _ rest, i+1 => childAt rest i

theorem Fitted.childAt (h : Fitted d args fs) (p : Data.childAt args i = some v) :
    fs[i]? = some (.explicit,.var 0) ∧ Valid d v ∧ sizeOf v < sizeOf args := by
  cases args with
  | nil => simp [Data.childAt] at p
  | plain x tail =>
    cases h with
    | plain _ _ _ q =>
      cases i with
      | zero => contradiction
      | succ i =>
        obtain ⟨e,r,s⟩ := Fitted.childAt (i := i) q p
        exact ⟨e,r,by simp; omega⟩
  | child x tail =>
    cases h with
    | child hx q =>
      cases i with
      | zero => simp [Data.childAt] at p; subst v; exact ⟨rfl,hx,by simp; omega⟩
      | succ i =>
        obtain ⟨e,r,s⟩ := Fitted.childAt (i := i) q p
        exact ⟨e,r,by simp; omega⟩

termination_by structural args

def descend : Value → List Nat → Option Value
  | v, [] => some v
  | .node _ args, i :: path => (childAt args i).bind (fun x => descend x path)

theorem structural (h : Valid d t) (p : descend t (i :: path) = some v) :
    Valid d v ∧ sizeOf v < sizeOf t := by
  induction path generalizing t i with
  | nil =>
    cases h with
    | node _ q =>
      simp [descend] at p
      obtain ⟨_,r,s⟩ := q.childAt p
      exact ⟨r,by simp; omega⟩
  | cons j path ih =>
    cases h with
    | node _ q =>
      obtain ⟨_,r,s⟩ := Option.bind_eq_some_iff.mp p
      obtain ⟨_,hx,lt⟩ := q.childAt r
      obtain ⟨hv,lt'⟩ := ih hx s
      exact ⟨hv,by simp; omega⟩

/-- A dependent eliminator. The handler receives the original fields and
    one recursive result for each child, indexed by its actual value. -/
def eliminate {d : Decl} {P : Value → Sort u}
    (step : ∀ tag args, Valid d (.node tag args) →
      (∀ i v, childAt args i = some v → P v) → P (.node tag args))
    (v : Value) (h : Valid d v) : P v :=
  match v with
  | .node tag args => step tag args h fun i x e =>
    have p := structural (path := []) h (v := x) (i := i) (by simp [descend,e])
    eliminate step x p.1
termination_by sizeOf v
decreasing_by exact p.2

/-- Adapter from the dependent handler convention to the fold convention:
    keep payloads and replace each child in place with its own hypothesis. -/
def adapt {α : Type} (args : Args) (ih : ∀ i v, childAt args i = some v → α) :
    List (Term ⊕ α) :=
  match args with
  | .nil => []
  | .plain x tail => .inl x :: adapt tail (fun i v p => ih (i+1) v p)
  | .child x tail => .inr (ih 0 x rfl) :: adapt tail (fun i v p => ih (i+1) v p)

def fold {α : Type} (step : Nat → List (Term ⊕ α) → α) (v : Value) (h : Valid d v) : α :=
  eliminate (P := fun _ => α) (fun tag args _ ih => step tag (adapt args ih)) v h

theorem fold_node {α : Type} (step : Nat → List (Term ⊕ α) → α)
    (h : Valid d (.node tag args)) :
    fold step _ h = step tag (adapt args fun i v e =>
      fold step v (structural (path := []) h (i := i) (v := v) (by simp [descend,e])).1) := by
  unfold fold
  rw [eliminate.eq_1]

/-- Flat constructor arms, with `none` denoting a catch-all. -/
def matchesTag (tag : Nat) (pat : Option Nat) := pat.isNone || pat == some tag

def covered (d : Decl) (arms : List (Option Nat)) : Bool :=
  (List.range d.length).all fun tag => arms.any (matchesTag tag)

theorem coverage (h : covered d arms = true) (v : Valid d (.node tag args)) :
    ∃ pat ∈ arms, matchesTag tag pat = true := by
  cases v with
  | node e _ =>
    obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp e
    exact List.any_eq_true.mp (List.all_eq_true.mp h tag (List.mem_range.mpr lt))

/-- Reorder an exhaustive table to constructor order. The result has one
    entry per tag. Selection uses no pattern search once the table is built. -/
def compile {α : Type} (d : Decl) (arms : List (Nat × α)) : List (Option α) :=
  (List.range d.length).map fun tag => arms.lookup tag

theorem select_compiled (h : Valid d (.node tag args)) (arms : List (Nat × α)) :
    (compile d arms)[tag]? = some (arms.lookup tag) := by
  cases h with
  | node e _ =>
    obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp e
    simp [compile, lt]

/-- Matching as elimination with unused induction hypotheses. Reducing one
    node selects the same branch as the original tag lookup, regardless
    of the number or size of recursive fields. -/
def dispatch (arms : List (Nat × (Args → α))) (v : Value) (h : Valid d v) : Option α :=
  eliminate (P := fun _ => Option α) (fun tag args _ _ => do
    let some f ← (compile d arms)[tag]? | none
    return f args) v h

theorem dispatch_node (arms : List (Nat × (Args → α))) (h : Valid d (.node tag args)) :
    dispatch arms _ h = (arms.lookup tag).map (fun f => f args) := by
  unfold dispatch
  rw [eliminate.eq_1, select_compiled h]
  cases arms.lookup tag <;> rfl

end Naktam.Data
