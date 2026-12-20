import Naktam.Syntax

namespace Naktam.Term

variable (t : Term) (ρ τ : Ren) (σ δ : Sub)

theorem rename_rename : rename ρ (rename τ t) = rename (ρ ∘ τ) t := by
  have h (f g : Ren) : up f ∘ up g = up (f ∘ g) := by funext i; cases i <;> rfl
  induction t generalizing ρ τ <;> simp_all only [rename, Function.comp_apply]

theorem sub_rename : sub σ (rename ρ t) = sub (σ ∘ ρ) t := by
  have h (f : Sub) (g : Ren) : lift f ∘ up g = lift (f ∘ g) := by funext i; cases i <;> rfl
  induction t generalizing σ ρ <;> simp_all only [rename, sub, Function.comp_apply]

theorem rename_sub : rename ρ (sub σ t) = sub (rename ρ ∘ σ) t := by
  have h (f : Ren) (g : Sub) : rename (up f) ∘ lift g = lift (rename f ∘ g) := by
    funext i
    cases i with
    | zero => rfl
    | succ => simp only [Function.comp_apply, lift, shift, rename_rename]; rfl
  induction t generalizing ρ σ <;> simp_all only [rename, sub, Function.comp_apply]

theorem sub_shift : sub (lift σ) (shift t) = shift (sub σ t) := by
  rw [shift, sub_rename, rename_sub]; rfl

theorem sub_sub : sub σ (sub δ t) = sub (sub σ ∘ δ) t := by
  have h (f g : Sub) : sub (lift f) ∘ lift g = lift (sub f ∘ g) := by
    funext i
    cases i with
    | zero => rfl
    | succ => exact sub_shift _ _
  induction t generalizing σ δ <;> simp_all only [sub, Function.comp_apply]

theorem sub_id : sub var t = t := by
  have h : lift var = var := by funext i; cases i <;> rfl
  induction t <;> simp_all only [sub]

@[simp] theorem instantiate_shift (x : Term) : instantiate (shift t) x = t := by
  rw [instantiate, shift, sub_rename]; exact sub_id t

theorem sub_instantiate (x : Term) :
    sub σ (instantiate t x) = instantiate (sub (lift σ) t) (sub σ x) := by
  unfold instantiate
  rw [sub_sub, sub_sub]
  congr 1
  funext i
  cases i with
  | zero => rfl
  | succ => exact (instantiate_shift _ _).symm

theorem rename_instantiate (x : Term) :
    rename ρ (instantiate t x) = instantiate (rename (up ρ) t) (rename ρ x) := by
  unfold instantiate
  rw [rename_sub, sub_rename]
  congr 1
  funext i; cases i <;> rfl

variable {t : Term} {n m : Nat}

theorem Scoped.rename (ht : Scoped n t) (h : ∀ i, i < n → ρ i < m) : Scoped m (t.rename ρ) := by
  have under {f : Ren} {a b : Nat} (hf : ∀ i, i < a → f i < b) :
      ∀ i, i < a+1 → up f i < b+1 := by
    intro i hi; cases i <;> simp [up] at *; exact hf _ hi
  induction t generalizing n m ρ <;> simp only [Term.rename, Scoped] at ht ⊢
  case var => exact h _ ht
  case pi ia ib => exact ⟨ia _ ht.1 h, ib _ ht.2 (under h)⟩
  case lam ib => exact ib _ ht (under h)
  case app i j | ann i j => exact ⟨i _ ht.1 h, j _ ht.2 h⟩
  case eq i j k => exact ⟨i _ ht.1 h, j _ ht.2.1 h, k _ ht.2.2 h⟩
  case transport i j k l r s =>
    obtain ⟨a, b, c, d, e, f⟩ := ht
    exact ⟨i _ a h, j _ b h, k _ c h, l _ d h, r _ e h, s _ f h⟩

theorem Scoped.sub (ht : Scoped n t) (h : ∀ i, i < n → Scoped m (σ i)) : Scoped m (t.sub σ) := by
  have under {f : Sub} {a b : Nat} (hf : ∀ i, i < a → Scoped b (f i)) :
      ∀ i, i < a+1 → Scoped (b+1) (lift f i) := by
    intro i hi
    cases i with
    | zero => simp [lift, Scoped]
    | succ => exact Scoped.rename _ (hf _ (Nat.lt_of_succ_lt_succ hi)) (fun _ => Nat.succ_lt_succ)
  induction t generalizing n m σ <;> simp only [Term.sub, Scoped] at ht ⊢
  case var => exact h _ ht
  case pi ia ib => exact ⟨ia _ ht.1 h, ib _ ht.2 (under h)⟩
  case lam ib => exact ib _ ht (under h)
  case app i j | ann i j => exact ⟨i _ ht.1 h, j _ ht.2 h⟩
  case eq i j k => exact ⟨i _ ht.1 h, j _ ht.2.1 h, k _ ht.2.2 h⟩
  case transport i j k l r s =>
    obtain ⟨a, b, c, d, e, f⟩ := ht
    exact ⟨i _ a h, j _ b h, k _ c h, l _ d h, r _ e h, s _ f h⟩

theorem Scoped.instantiate {x : Term} (ht : Scoped (n+1) t) (hx : Scoped n x) :
    Scoped n (t.instantiate x) := by
  apply Scoped.sub _ ht
  intro i hi
  cases i with
  | zero => exact hx
  | succ => exact Nat.lt_of_succ_lt_succ hi

end Naktam.Term
