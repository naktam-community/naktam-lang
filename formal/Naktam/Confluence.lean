import Naktam.Reduction

namespace Naktam
open Term

/-- Parallel contractions, used only to show that a common reduct is a
    transitive notion of conversion. No normalization hypothesis. -/
inductive Par : Term → Term → Prop where
  | var : Par (.var i) (.var i)
  | sort : Par (.sort s) (.sort s)
  | nat : Par .nat .nat
  | lit : Par (.lit n) (.lit n)
  | refl : Par .refl .refl
  | beta : Par b c → Par x y → Par (.app (.lam b) x) (instantiate c y)
  | strip : Par t u → Par (.ann t a) u
  | ann : Par t u → Par a b → Par (.ann t a) (.ann u b)
  | app : Par f g → Par x y → Par (.app f x) (.app g y)
  | lam : Par x y → Par (.lam x) (.lam y)
  | pi : Par a c → Par b d → Par (.pi m a b) (.pi m c d)
  | eq : Par a b → Par x u → Par y v → Par (.eq a x y) (.eq b u v)
  | transport : Par a b → Par x u → Par y v → Par p q → Par e d → Par w z →
      Par (.transport s a x y p e w) (.transport s b u v q d z)

theorem Par.same (t : Term) : Par t t := by
  induction t <;> first | apply Par.app <;> assumption | apply Par.ann <;> assumption
                        | constructor <;> assumption

theorem Par.rename (h : Par t u) (ρ : Ren) : Par (t.rename ρ) (u.rename ρ) := by
  induction h generalizing ρ <;> simp only [Term.rename, rename_instantiate]
  case app i j => exact .app (i _) (j _)
  case ann i j => exact .ann (i _) (j _)
  all_goals constructor <;> apply_assumption

theorem Par.sub (h : Par t u) (g : ∀ i, Par (σ i) (δ i)) : Par (t.sub σ) (u.sub δ) := by
  have under {f k : Sub} (p : ∀ i, Par (f i) (k i)) : ∀ i, Par (lift f i) (lift k i) := by
    intro i; cases i with
    | zero => exact .var
    | succ j => exact (p j).rename _
  induction h generalizing σ δ <;> simp only [Term.sub, sub_instantiate]
  case var => exact g _
  case beta i j => exact .beta (i (under g)) (j g)
  case lam i => exact .lam (i (under g))
  case pi i j => exact .pi (i g) (j (under g))
  case ann i j => exact .ann (i g) (j g)
  all_goals constructor <;> apply_assumption <;> exact g

theorem Par.instantiate (h : Par b c) (p : Par x y) : Par (b.instantiate x) (c.instantiate y) := by
  apply h.sub; intro i; cases i with
  | zero => exact p
  | succ => exact .var

def develop : Term → Term
  | .app (.lam b) x => instantiate (develop b) (develop x)
  | .app f x => .app (develop f) (develop x)
  | .ann t _ => develop t
  | .lam b => .lam (develop b)
  | .pi m a b => .pi m (develop a) (develop b)
  | .eq a x y => .eq (develop a) (develop x) (develop y)
  | .transport s a x y p e v => .transport s (develop a) (develop x) (develop y)
      (develop p) (develop e) (develop v)
  | t => t

theorem Par.triangle (h : Par t u) : Par u (develop t) := by
  induction h
  case beta i j => exact i.instantiate j
  case app f _ _ _ hf _ i j =>
    cases f <;> try exact .app i j
    cases hf; cases i; exact .beta (by assumption) j
  case strip i => exact i
  case ann i _ => exact .strip i
  all_goals simp only [develop]; constructor <;> assumption

theorem Par.red (h : Par t u) : Red t u := by
  induction h
  case beta i j => exact .trans (.app (.lam i) j) .beta
  case strip i => exact .trans .strip i
  case ann i j => exact .ann i j
  case app i j => exact .app i j
  case lam i => exact .lam i
  case pi i j => exact .pi i j
  case eq i j k => exact .eq i j k
  case transport i j k l m o => exact .transport i j k l m o
  all_goals exact .same

/-- Induction over sequences of parallel steps. -/
theorem Red.sequence {P : Term → Term → Prop} (step : ∀ {t u}, Par t u → P t u)
    (join : ∀ {t u v}, P t u → P u v → P t v) (h : Red t u) : P t u := by
  suffices ∀ f : Term → Term, (∀ {x y}, Par x y → Par (f x) (f y)) → P (f t) (f u) from
    this id (fun h => h)
  induction h <;> intro f hf
  case same => exact step (.same _)
  case trans i j => exact join (i f hf) (j f hf)
  case beta => exact step (hf (.beta (.same _) (.same _)))
  case strip => exact step (hf (.strip (.same _)))
  case lam i => exact i (fun t => f (.lam t)) (fun p => hf (.lam p))
  case app _ g x _ _ _ i j =>
    exact join
      (i (fun t => f (.app t x)) (fun p => hf (.app p (.same _))))
      (j (fun t => f (.app g t)) (fun p => hf (.app (.same _) p)))
  case ann _ u a _ _ _ i j =>
    exact join
      (i (fun t => f (.ann t a)) (fun p => hf (.ann p (.same _))))
      (j (fun t => f (.ann u t)) (fun p => hf (.ann (.same _) p)))
  case pi _ c b _ m _ _ i j =>
    exact join
      (i (fun t => f (.pi m t b)) (fun p => hf (.pi p (.same _))))
      (j (fun t => f (.pi m c t)) (fun p => hf (.pi (.same _) p)))
  case eq _ b x u y _ _ _ _ i j k =>
    exact join
      (i (fun t => f (.eq t x y)) (fun p => hf (.eq p (.same _) (.same _)))) (join
      (j (fun t => f (.eq b t y)) (fun p => hf (.eq (.same _) p (.same _))))
      (k (fun t => f (.eq b u t)) (fun p => hf (.eq (.same _) (.same _) p))))
  case transport _ b x u y v p q e d w _ s _ _ _ _ _ _ i j k l m o =>
    have r := Par.same
    exact join (i (fun t => f (.transport s t x y p e w)) (fun h => hf (.transport h (r _) (r _) (r _) (r _) (r _)))) (join
      (j (fun t => f (.transport s b t y p e w)) (fun h => hf (.transport (r _) h (r _) (r _) (r _) (r _)))) (join
      (k (fun t => f (.transport s b u t p e w)) (fun h => hf (.transport (r _) (r _) h (r _) (r _) (r _)))) (join
      (l (fun t => f (.transport s b u v t e w)) (fun h => hf (.transport (r _) (r _) (r _) h (r _) (r _)))) (join
      (m (fun t => f (.transport s b u v q t w)) (fun h => hf (.transport (r _) (r _) (r _) (r _) h (r _))))
      (o (fun t => f (.transport s b u v q d t)) (fun h => hf (.transport (r _) (r _) (r _) (r _) (r _) h)))))))

theorem Red.diamond (h : Red t u) : ∀ {v}, Par t v → ∃ w, Par u w ∧ Red v w := by
  refine Red.sequence (P := fun t u => ∀ {v}, Par t v → ∃ w, Par u w ∧ Red v w) ?_ ?_ h
  · intro _ _ h; exact fun p => ⟨_, h.triangle, p.triangle.red⟩
  · intro _ _ _ i j
    intro v p
    obtain ⟨_, q, r⟩ := i p
    obtain ⟨_, m, n⟩ := j q
    exact ⟨_, m, r.trans n⟩

theorem Red.confluent (h : Red t u) : ∀ {v}, Red t v → Converts u v := by
  refine Red.sequence (P := fun t u => ∀ {v}, Red t v → Converts u v) ?_ ?_ h
  · intro _ _ h
    intro v p
    obtain ⟨_, q, r⟩ := p.diamond h
    exact ⟨_, r, q.red⟩
  · intro _ _ _ i j
    intro v p
    obtain ⟨_, q, r⟩ := i p
    obtain ⟨_, m, n⟩ := j q
    exact ⟨_, m, r.trans n⟩

theorem Converts.trans (h : Converts t u) (p : Converts u v) : Converts t v := by
  obtain ⟨_, a, b⟩ := h
  obtain ⟨_, c, d⟩ := p
  obtain ⟨_, i, j⟩ := b.confluent c
  exact ⟨_, a.trans i, d.trans j⟩

end Naktam
