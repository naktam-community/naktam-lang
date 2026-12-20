import Naktam.Substitution

namespace Naktam
open Term

/-- Compatible reduction. No evaluation strategy, cost model, or reliance on
    the equality of Rust normal forms in the specification. -/
inductive Red : Term → Term → Prop where
  | same : Red t t
  | trans : Red t u → Red u v → Red t v
  | beta : Red (.app (.lam b) x) (instantiate b x)
  | ann : Red t u → Red a b → Red (.ann t a) (.ann u b)
  | transport : Red a b → Red x u → Red y v → Red p q → Red e d → Red w z →
      Red (.transport s a x y p e w) (.transport s b u v q d z)
  | strip : Red (.ann t a) t
  | app : Red f g → Red x y → Red (.app f x) (.app g y)
  | lam : Red x y → Red (.lam x) (.lam y)
  | pi : Red a c → Red b d → Red (.pi m a b) (.pi m c d)
  | eq : Red a b → Red x u → Red y v → Red (.eq a x y) (.eq b u v)

theorem Red.rename (h : Red t u) (ρ : Ren) : Red (t.rename ρ) (u.rename ρ) := by
  induction h generalizing ρ <;> try simp only [Term.rename, rename_instantiate]
  case trans h₁ h₂ => exact .trans (h₁ _) (h₂ _)
  case same => exact .same
  case beta => exact .beta
  case strip => exact .strip
  case ann i j => exact .ann (i _) (j _)
  case transport i j k l m o => exact .transport (i _) (j _) (k _) (l _) (m _) (o _)
  case app i j => exact .app (i _) (j _)
  case lam i => exact .lam (i _)
  case pi i j => exact .pi (i _) (j _)
  case eq i j k => exact .eq (i _) (j _) (k _)

theorem Red.sub (h : Red t u) (σ : Sub) : Red (t.sub σ) (u.sub σ) := by
  induction h generalizing σ <;> try simp only [Term.sub, sub_instantiate]
  case trans h₁ h₂ => exact .trans (h₁ _) (h₂ _)
  case same => exact .same
  case beta => exact .beta
  case strip => exact .strip
  case ann i j => exact .ann (i _) (j _)
  case transport i j k l m o => exact .transport (i _) (j _) (k _) (l _) (m _) (o _)
  case app i j => exact .app (i _) (j _)
  case lam i => exact .lam (i _)
  case pi i j => exact .pi (i _) (j _)
  case eq i j k => exact .eq (i _) (j _) (k _)

theorem Red.scoped (h : Red t u) (ht : Scoped n t) : Scoped n u := by
  induction h generalizing n <;> try simp only [Scoped] at *
  case same => exact ht
  case trans i j => exact j (i ht)
  case beta => exact ht.1.instantiate ht.2
  case strip => exact ht.1
  case transport i j k l m o =>
    obtain ⟨a,b,c,d,e,f⟩ := ht
    exact ⟨i a, j b, k c, l d, m e, o f⟩
  case app i j | ann i j | pi i j => exact ⟨i ht.1, j ht.2⟩
  case lam i => exact i ht
  case eq i j k => exact ⟨i ht.1, j ht.2.1, k ht.2.2⟩

def Converts (a b : Term) := ∃ u, Red a u ∧ Red b u

theorem Converts.rename (h : Converts a b) (ρ : Ren) : Converts (a.rename ρ) (b.rename ρ) :=
  let ⟨_, x, y⟩ := h; ⟨_, x.rename ρ, y.rename ρ⟩

theorem Converts.sub (h : Converts a b) (σ : Sub) : Converts (a.sub σ) (b.sub σ) :=
  let ⟨_, x, y⟩ := h; ⟨_, x.sub σ, y.sub σ⟩

end Naktam
