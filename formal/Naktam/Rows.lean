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

end Naktam.Rows
