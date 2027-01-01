import Naktam.Canonical

namespace Naktam.SpineSupport
open Canonical

/-- One bit of an occurrence summary. Tags need not be injective. A binder
    introduces a fixed variable and shifts the tags of outer variables. -/
def under (tag : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => tag i

def marked (tag : Nat → Nat) (key : Nat) : Term → Prop
  | .var i => tag i = key
  | .pi _ a b => marked tag key a ∨ marked (under tag) key b
  | .lam b => marked (under tag) key b
  | .app f x | .ann f x => marked tag key f ∨ marked tag key x
  | .eq a x y => marked tag key a ∨ marked tag key x ∨ marked tag key y
  | .transport _ a x y p e v => marked tag key a ∨ marked tag key x ∨ marked tag key y ∨
      marked tag key p ∨ marked tag key e ∨ marked tag key v
  | _ => False

def confined (σ : Term.Sub) (tag : Nat → Nat) (key : Nat) :=
  ∀ i, tag i ≠ key → σ i = .var i

theorem lift {σ tag key} (h : confined σ tag key) :
    confined (Term.lift σ) (under tag) key := by
  intro i miss
  cases i with
  | zero => rfl
  | succ i => rw [Term.lift, h i miss]; rfl

theorem absent (t : Term) {σ tag key} (h : confined σ tag key)
    (miss : ¬ marked tag key t) : fixed σ t := by
  induction t generalizing σ tag <;> simp only [marked, not_or, fixed] at *
  case var i => exact h i miss
  case lam b ih => exact ih (lift h) miss
  case pi m a b ia ib => exact ⟨ia h miss.1, ib (lift h) miss.2⟩
  case app f x i j => exact ⟨i h miss.1, j h miss.2⟩
  case ann f x i j => exact ⟨i h miss.1, j h miss.2⟩
  case eq a x y i j k => exact ⟨i h miss.1, j h miss.2.1, k h miss.2.2⟩
  case transport r a x y p e v ia ix iy ip ie iv =>
    obtain ⟨ha, hx, hy, hp, he, hv⟩ := miss
    exact ⟨ia h ha, ix h hx, iy h hy, ip h hp, ie h he, iv h hv⟩
  all_goals trivial

/-- Missing the key in the union over all arguments licenses reusing the
    entire vector. This does not require that the head stay unchanged. -/
theorem reuse (f : Term) (xs : List Term) {σ tag key} (h : confined σ tag key)
    (miss : ¬ ∃ x ∈ xs, marked tag key x) :
    (spine f xs).sub σ = spine (f.sub σ) xs := by
  apply spine_fixed
  exact fun x hx => absent x h fun hit => miss ⟨x, hx, hit⟩

end Naktam.SpineSupport
