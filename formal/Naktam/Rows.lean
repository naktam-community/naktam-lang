import Naktam.Soundness

namespace Naktam.Rows

/-- Finite, first binding wins. Only lookup is observable here, not key
    order or the cost of copying a runtime thunk. -/
abbrev Fields := List (String × Term)

def lookup (k : String) : Fields → Option Term
  | [] => none
  | (name,t) :: rest => if k = name then some t else lookup k rest

def copy (r : Fields) (src dst : String) : Fields :=
  match lookup src r with
  | none => []
  | some t => [(dst,t)]

def overlay (left right : Fields) := right ++ left

theorem lookup_copy : lookup k (copy r src dst) = if k = dst then lookup src r else none := by
  unfold copy; cases lookup src r <;> simp [lookup]

theorem lookup_overlay : lookup k (overlay l r) = (lookup k r).or (lookup k l) := by
  induction r with
  | nil => rfl
  | cons p r ih =>
    unfold overlay at *; simp only [List.cons_append, lookup, ih]; split <;> rfl

def Small (Γ : Ctx) (a : Term) := ∃ s, HasType Γ a (.sort s) ∧ s ≠ .kind

def Field (Γ : Ctx) : Option Term → Option Term → Prop
  | none, none => True
  | some v, some a => Small Γ a ∧ HasType Γ v a
  | _, _ => False

def Fits (Γ : Ctx) (r schema : Fields) := ∀ k, Field Γ (lookup k r) (lookup k schema)

theorem Fits.project (h : Fits Γ r schema) (p : lookup k schema = some a) :
    Small Γ a ∧ ∃ v, lookup k r = some v ∧ HasType Γ v a := by
  have q := h k; rw [p] at q
  cases e : lookup k r <;> simp_all [Field]

theorem Fits.no_resize (h : Fits Γ r schema) (p : lookup k schema = some a) :
    ¬ Converts a (.sort .type) := by
  intro e
  obtain ⟨s, ha, hs⟩ := (h.project p).1
  exact hs (Naktam.no_resize ha e)

theorem Fits.copy (h : Fits Γ r schema) (src dst : String) :
    Fits Γ (Rows.copy r src dst) (Rows.copy schema src dst) := by
  intro k; rw [lookup_copy, lookup_copy]; split
  · exact h src
  · trivial

theorem Fits.overlay (hl : Fits Γ l a) (hr : Fits Γ r b) :
    Fits Γ (Rows.overlay l r) (Rows.overlay a b) := by
  intro k; rw [lookup_overlay, lookup_overlay]
  have h := hr k
  cases e : lookup k r <;> cases f : lookup k b <;> rw [e,f] at h
  · exact hl k
  · contradiction
  · contradiction
  · exact h

/-- Paired labels read from the original patch, not the intermediate base. -/
def transfer (base patch : Fields) : List (String × String) → Fields
  | [] => base
  | (src, dst) :: rest => transfer (overlay base (copy patch src dst)) patch rest

theorem Fits.transfer (hl : Fits Γ l a) (hr : Fits Γ r b) (moves : List (String × String)) :
    Fits Γ (Rows.transfer l r moves) (Rows.transfer a b moves) := by
  induction moves generalizing l a with
  | nil => exact hl
  | cons move rest ih =>
    obtain ⟨src, dst⟩ := move
    exact ih (hl.overlay (hr.copy src dst))

theorem lookup_identity (labels : List String) :
    lookup k (transfer l r (labels.zip labels)) =
      if k ∈ labels then (lookup k r).or (lookup k l) else lookup k l := by
  induction labels generalizing l with
  | nil => simp [transfer]
  | cons x xs ih =>
    rw [List.zip_cons_cons, transfer, ih, lookup_overlay, lookup_copy]
    by_cases h : k = x
    · subst x
      cases lookup k r <;> simp
    · simp [h]

theorem transfer_overlay {labels : List String} (complete : ∀ k, lookup k r ≠ none → k ∈ labels) :
    lookup k (transfer l r (labels.zip labels)) = lookup k (overlay l r) := by
  rw [lookup_identity, lookup_overlay]
  by_cases h : k ∈ labels
  · simp [h]
  · have absent : lookup k r = none := by
      cases e : lookup k r with
      | none => rfl
      | some t => exact False.elim (h (complete k (by simp [e])))
    simp [h, absent]

/-- Model an exact input manifest. An absent key refutes membership. -/
def Manifest (keys : List String) (r : Fields) : Prop :=
  ∀ k, lookup k r ≠ none ↔ k ∈ keys

theorem Manifest.replace (h : Manifest keys r)
    (allowed : ∀ k, lookup k patch ≠ none → k ∈ keys) :
    Manifest keys (overlay r patch) := by
  intro k
  rw [lookup_overlay]
  cases e : lookup k patch with
  | none => exact h k
  | some v => exact ⟨fun _ => allowed k (by simp [e]), fun _ => by simp⟩

/-- The shared layout for map patches and build environments. -/
inductive Layout where
  | empty
  | field (key : String) (tail : Layout)
  | branch (left right : Layout)

def Layout.prepend : Layout → List String → List String
  | .empty, xs => xs
  | .field k rest, xs => k :: rest.prepend xs
  | .branch l r, xs => l.prepend (r.prepend xs)

/-- Every cell in the layout carries a value of the same element type. -/
inductive Payload (Γ : Ctx) (a : Term) : Layout → Fields → Prop where
  | empty : Payload Γ a .empty []
  | field (k : String) (v : HasType Γ x a) (tail : Payload Γ a t xs) :
      Payload Γ a (.field k t) ((k, x) :: xs)
  | branch (left : Payload Γ a l xs) (right : Payload Γ a r ys) :
      Payload Γ a (.branch l r) (xs ++ ys)

theorem Payload.labels (p : Payload Γ a layout patch) (suffix : List String) :
    layout.prepend suffix = patch.map Prod.fst ++ suffix := by
  induction p generalizing suffix with
  | empty => rfl
  | field _ _ _ ih => simp [Layout.prepend, ih]
  | branch _ _ l r => simp [Layout.prepend, l, r, List.append_assoc]

theorem Payload.read (p : Payload Γ a layout patch) (hit : lookup k patch = some x) :
    k ∈ patch.map Prod.fst ∧ HasType Γ x a := by
  induction p with
  | empty => simp [lookup] at hit
  | field key typed _ ih =>
    simp only [lookup] at hit
    split at hit
    · cases hit; exact ⟨by simp_all, typed⟩
    · exact ⟨List.mem_cons_of_mem _ (ih hit).1, (ih hit).2⟩
  | branch _ _ l r =>
    rw [List.map_append, List.mem_append]
    rw [← overlay, lookup_overlay, Option.or_eq_some_iff] at hit
    rcases hit with hit | ⟨_, hit⟩
    · exact ⟨.inl (l hit).1, (l hit).2⟩
    · exact ⟨.inr (r hit).1, (r hit).2⟩

/-- A policy checked over the layout covers every actual field, including
    cells that a first-hit lookup might not observe. -/
theorem Payload.authorized (p : Payload Γ a layout fields) (allowed : String → Prop)
    (policy : ∀ k, k ∈ layout.prepend [] → allowed k) (entry : (k, x) ∈ fields) :
    allowed k ∧ HasType Γ x a := by
  constructor
  · apply policy
    rw [p.labels, List.append_nil]
    exact List.mem_map.mpr ⟨(k, x), entry, rfl⟩
  · clear policy
    induction p with
    | empty => contradiction
    | field _ typed _ ih =>
      rcases List.mem_cons.mp entry with eq | tail
      · cases eq; exact typed
      · exact ih tail
    | branch _ _ l r => exact (List.mem_append.mp entry).elim l r

theorem Manifest.replaceProduct (h : Manifest keys r) (p : Payload Γ a layout patch)
    (allowed : ∀ k, k ∈ layout.prepend [] → k ∈ keys) :
    Manifest keys (overlay r patch) := by
  apply h.replace
  intro k present
  cases e : lookup k patch with
  | none => contradiction
  | some x => apply allowed; simpa [p.labels] using (p.read e).1

def probe (r : Fields) (k : String) (hit : Term → α) (miss : lookup k r = none → α) : α :=
  match e : lookup k r with
  | some v => hit v
  | none => miss e

theorem probe_lookup : probe r k some (fun _ => none) = lookup k r := by
  unfold probe; split <;> simp_all

def get (h : Manifest keys r) (p : k ∈ keys) : Term :=
  probe r k id (fun e => False.elim ((h k).mpr p e))

theorem probe_get (h : Manifest keys r) (p : k ∈ keys) :
    lookup k r = some (get h p) := by
  unfold get probe
  split
  · assumption
  · exact False.elim ((h k).mpr p (by assumption))

end Naktam.Rows
