import Naktam.Typing

namespace Naktam
open Term

def Renames (Γ Δ : Ctx) (ρ : Ren) := ∀ i a, Γ i = some a → Δ (ρ i) = some (rename ρ a)

theorem Renames.under (h : Renames Γ Δ ρ) (a : Term) :
    Renames (push Γ a) (push Δ (a.rename ρ)) (up ρ) := by
  have comm (t : Term) : shift (t.rename ρ) = rename (up ρ) (shift t) := by
    simp only [shift, rename_rename]; rfl
  intro i b hb
  cases i with
  | zero => simp [push] at hb; subst b; exact congrArg some (comm a)
  | succ i =>
    obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp hb
    simp [push, up, h i u hu, comm]

theorem HasType.rename (ht : HasType Γ t a) (h : Renames Γ Δ ρ) :
    HasType Δ (t.rename ρ) (a.rename ρ) := by
  induction ht generalizing Δ ρ <;> try simp only [Term.rename, rename_instantiate]
  case localVar hi => exact .localVar (h _ _ hi)
  case prop => exact .prop
  case type => exact .type
  case nat => exact .nat
  case lit => exact .lit
  case pi m _ i j => exact .pi (i h) m (j (h.under _))
  case lam m _ _ i j k => exact .lam (i h) m (j (h.under _)) (k (h.under _))
  case app k i j => exact .app (k (h.under _)) (i h) (j h)
  case ann i j => exact .ann (i h) (j h)
  case eq i j k => exact .eq (i h) (j h) (k h)
  case refl c i j k => exact .refl (i h) (j h) (k h) (c.rename _)
  case transport ha hs _ _ _ _ _ i j k l m o =>
    exact .transport (i h) (ha.imp_right (by intro e; rw [e]; rfl)) hs
      (j h) (k h) (l h) (m h) (o h)
  case reduce r i => exact .reduce (i h) (r.rename _)
  case conv c i j => exact .conv (i h) (j h) (c.rename _)

theorem HasType.weaken (ht : HasType Γ t a) (b : Term) :
    HasType (push Γ b) (shift t) (shift a) := by
  apply ht.rename
  intro i u hu; simp [push, hu]

def Replaces (Γ Δ : Ctx) (σ : Sub) := ∀ i a, Γ i = some a → HasType Δ (σ i) (a.sub σ)

theorem Replaces.under (h : Replaces Γ Δ σ) (a : Term) :
    Replaces (push Γ a) (push Δ (a.sub σ)) (lift σ) := by
  intro i b hb
  cases i with
  | zero => simp [push] at hb; subst b; rw [sub_shift]; exact .localVar rfl
  | succ i =>
    obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp hb
    rw [sub_shift]; exact (h i u hu).weaken _

theorem HasType.sub (ht : HasType Γ t a) (h : Replaces Γ Δ σ) :
    HasType Δ (t.sub σ) (a.sub σ) := by
  induction ht generalizing Δ σ <;> try simp only [Term.sub, sub_instantiate]
  case localVar hi => exact h _ _ hi
  case prop => exact .prop
  case type => exact .type
  case nat => exact .nat
  case lit => exact .lit
  case pi m _ i j => exact .pi (i h) m (j (h.under _))
  case lam m _ _ i j k => exact .lam (i h) m (j (h.under _)) (k (h.under _))
  case app k i j => exact .app (k (h.under _)) (i h) (j h)
  case ann i j => exact .ann (i h) (j h)
  case eq i j k => exact .eq (i h) (j h) (k h)
  case refl c i j k => exact .refl (i h) (j h) (k h) (c.sub _)
  case transport ha hs _ _ _ _ _ i j k l m o =>
    exact .transport (i h) (ha.imp_right (by intro e; rw [e]; rfl)) hs
      (j h) (k h) (l h) (m h) (o h)
  case reduce r i => exact .reduce (i h) (r.sub _)
  case conv c i j => exact .conv (i h) (j h) (c.sub _)

theorem HasType.instantiate (ht : HasType (push Γ a) t b) (hx : HasType Γ x a) :
    HasType Γ (t.instantiate x) (b.instantiate x) := by
  apply ht.sub
  intro i u hu
  cases i with
  | zero =>
    simp [push] at hu; subst u
    change HasType Γ x (Term.instantiate (shift a) x)
    rw [instantiate_shift]; exact hx
  | succ i =>
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp hu
    change HasType Γ (.var i) (Term.instantiate (shift v) x)
    rw [instantiate_shift]; exact .localVar hv

end Naktam
