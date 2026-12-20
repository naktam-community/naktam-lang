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

/-- Non-indexed private signatures. `var 0` in the declaration denotes a
    recursive field; the carrier can itself be open in the output context.
    Bind all fields in order, *then* one hypothesis per child. -/
def fixedResult : Bool → Term
  | false => .sort .type
  | true => .pi .explicit .nat (.sort .type)

private def arrow (m : Mode) (a b : Term) : Term := .pi m a (shift b)

private def hypotheses (table : Bool) : List Field → Term
  | [] => fixedResult table
  | (_,a) :: fs =>
    let tail := hypotheses table fs
    if a == .var 0 then arrow .explicit (fixedResult table) tail else tail

private def domains (carrier result : Term) : List Field → Term
  | [] => result
  | (m,a) :: fs => arrow m (if a == .var 0 then carrier else a) (domains carrier result fs)

def familySignature (carrier : Term) (table : Bool) : Decl → Term
  | [] => arrow .explicit carrier (fixedResult table)
  | fs :: rest => arrow .explicit (domains carrier (hypotheses table fs) fs)
      (familySignature carrier table rest)

private theorem arrow_kind (ha : HasType Γ a (.sort s)) (hm : m ≠ .evidence)
    (hb : HasType Γ b (.sort .kind)) : HasType Γ (arrow m a b) (.sort .kind) := by
  have h := HasType.pi ha (m := m) (fun e => False.elim (hm e))
    (show HasType (push Γ a) (shift b) (.sort .kind) from hb.weaken a)
  cases s <;> exact h

private theorem fixed_kind : HasType Γ (fixedResult table) (.sort .kind) := by
  cases table
  · exact .type
  · exact arrow_kind .nat (m := .explicit) (by decide) .type

private theorem hypotheses_kind (fs : List Field) :
    HasType Γ (hypotheses table fs) (.sort .kind) := by
  induction fs with
  | nil => exact fixed_kind
  | cons f fs ih =>
    unfold hypotheses; dsimp only; split
    · exact arrow_kind fixed_kind (by decide) ih
    · exact ih

private theorem domains_kind (hc : HasType Γ carrier (.sort .type))
    (hr : HasType Γ result (.sort .kind)) (hp : ∀ f ∈ fs, Positive f) :
    HasType Γ (domains carrier result fs) (.sort .kind) := by
  induction fs with
  | nil => exact hr
  | cons f fs ih =>
    obtain ⟨m,a⟩ := f
    have tail := ih (fun f h => hp f (List.mem_cons_of_mem _ h))
    have h := hp (m,a) (by simp)
    rcases h with e | ⟨hm,_,s,ha,_⟩
    · cases e; exact arrow_kind hc (by decide) tail
    · have ren : Replaces empty Γ var := by intro i u hu; contradiction
      have dom : HasType Γ a (.sort s) := by simpa only [sub_id] using ha.sub ren
      unfold domains; split
      · exact arrow_kind hc hm tail
      · exact arrow_kind dom hm tail

/-- Formation of both generated signatures, not an assumption that arbitrary
    handlers implement a particular source-level matching lambda. -/
theorem familySignature_kind (hc : HasType Γ carrier (.sort .type))
    (hf : formed fuel depth d = true) :
    HasType Γ (familySignature carrier table d) (.sort .kind) := by
  induction d with
  | nil => exact arrow_kind hc (by decide) fixed_kind
  | cons fs rest ih =>
    have hp := fun f h => formation_sound hf (show fs ∈ fs :: rest by simp) (f := f) h
    simp only [formed, List.all_cons, Bool.and_eq_true] at hf
    exact arrow_kind (domains_kind hc (hypotheses_kind fs) hp) (by decide) (ih hf.2)

/-- A Nat-indexed family with a nullary base and a recursive constructor
    `{n : Nat} → D n → D (n+1)`. The private result ignores the constructor's
    result index but must bind the child's index in its original mode. -/
def indexedArm (carrier : Term) (table child : Bool) : Term :=
  let r := fixedResult table
  .pi .implicit .nat (arrow .explicit (.app (shift carrier) (.var 0))
    (if child then arrow .explicit r r else r))

def indexedSignature (carrier : Term) (table : Bool) : Term :=
  arrow .explicit (fixedResult table) (arrow .explicit (indexedArm carrier table true)
    (indexedArm carrier table false))

private theorem indexedArm_kind
    (hc : HasType Γ carrier (.pi .explicit .nat (.sort .type))) :
    HasType Γ (indexedArm carrier table child) (.sort .kind) := by
  have inst : HasType (push Γ .nat) (.app (shift carrier) (.var 0)) (.sort .type) :=
    HasType.app (m := .explicit) (b := .sort .type) (a := .nat) .type
      (hc.weaken .nat) (.localVar rfl)
  have tail : HasType (push Γ .nat) (if child then arrow .explicit (fixedResult table)
      (fixedResult table) else fixedResult table) (.sort .kind) := by
    split
    · exact arrow_kind fixed_kind (by decide) fixed_kind
    · exact fixed_kind
  exact HasType.pi (m := .implicit) .nat (by intro h; contradiction)
    (arrow_kind inst (by decide) tail)

theorem indexedSignature_kind
    (hc : HasType Γ carrier (.pi .explicit .nat (.sort .type))) :
    HasType Γ (indexedSignature carrier table) (.sort .kind) := by
  exact arrow_kind fixed_kind (by decide)
    (arrow_kind (indexedArm_kind hc) (by decide) (indexedArm_kind hc))

/-- The private family eliminator returns a term of the fixed sort Type.
    It does not take Type as an argument to a small motive. -/
abbrev FamilyStep := Nat → (args : Args) → (∀ i v, childAt args i = some v → Term) → Term

def family (step : FamilyStep) (v : Value) (h : Valid d v) : Term :=
  eliminate (P := fun _ => Term) (fun tag args _ ih => step tag args ih) v h

def FormsTypes (d : Decl) (step : FamilyStep) (result : Term := .sort .type) : Prop :=
  ∀ tag args, Valid d (.node tag args) → ∀ ih : ∀ i v, childAt args i = some v → Term,
    (∀ i v e, HasType empty (ih i v e) result) →
    HasType empty (step tag args ih) result

theorem family_typed (hs : FormsTypes d step result) (h : Valid d v) :
    HasType empty (family step v h) result := by
  refine eliminate (P := fun t => ∀ ht : Valid d t,
    HasType empty (family step t ht) result) ?_ v h h
  intro tag args valid ih hv
  unfold family
  rw [eliminate.eq_1]
  exact hs tag args valid _ (fun i x e => ih i x e _)

theorem familyTable_no_resize (hs : FormsTypes d step (fixedResult true)) (h : Valid d v)
    (index : Nat) : ¬ Converts (.app (family step v h) (.lit index)) (.sort .type) := by
  have ty : HasType empty (.app (family step v h) (.lit index)) (.sort .type) :=
    .app (a := .nat) (m := .explicit) (b := .sort .type) .type (family_typed hs h) .lit
  intro e
  have := Naktam.no_resize ty e
  contradiction

theorem family_no_resize (hs : FormsTypes d step) (h : Valid d v) :
    ¬ Converts (family step v h) (.sort .type) := by
  intro e
  have := Naktam.no_resize (family_typed hs h) e
  contradiction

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

namespace Naktam.Data.Indexed

/-- Model the nested split in tests/coverage.nk, allowing any positive
    literal offset and any number of nested constructor tests. -/
inductive Spine (α : Type) (k : Nat) : Nat → Type where
  | leaf : α → Spine α k 0
  | step : Spine α k i → Spine α k (i + (k + 1))

variable {α : Type} {k i : Nat}

def payload : ∀ {i}, Spine α k i → α
  | _, .leaf x => x
  | _, .step child => payload child

/-- The outer handler knows an equality about the index, not the shape
    of the child. A split must supply both handlers. Only an equality
    contradiction can discharge an omitted branch, and a successful step
    passes the cancelled equality to its own nested split. -/
def select : ∀ (depth : Nat) {i}, Spine α k i → i = depth * (k + 1) → α
  | 0, _, .leaf x, _ => x
  | 0, _, .step _, h => by simp at h
  | _+1, _, .leaf _, h => by simp [Nat.succ_mul] at h
  | d+1, _, .step child, h =>
    select d child (Nat.add_right_cancel (h.trans (Nat.succ_mul d (k + 1))))

theorem select_payload (depth : Nat) (v : Spine α k i) (h : i = depth * (k + 1)) :
    select depth v h = payload v := by
  induction depth generalizing i with
  | zero =>
    cases v with
    | leaf => rfl
    | step => simp at h
  | succ depth ih =>
    cases v with
    | leaf => simp [Nat.succ_mul] at h
    | step child => exact ih child (Nat.add_right_cancel (h.trans (Nat.succ_mul depth (k + 1))))

end Naktam.Data.Indexed
