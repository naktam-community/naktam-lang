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
