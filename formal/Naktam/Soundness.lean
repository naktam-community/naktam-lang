import Naktam.Beta
import Naktam.Universe
import Naktam.Checker

namespace Naktam
open Term

/-- Change the last assumption without changing de Bruijn references. -/
theorem HasType.changeDomain (ht : HasType (push Γ a) t b) (ha : HasType Γ a (.sort s))
    (r : Red a a') : HasType (push Γ a') t b := by
  have p : Replaces (push Γ a) (push Γ a') var := by
    intro i u hu
    rw [sub_id]
    cases i with
    | zero =>
      simp [push] at hu; subst u
      have v : HasType (push Γ a') (.var 0) (shift a') := .localVar rfl
      exact v.conv (ha.weaken a') ⟨_, .same, r.rename _⟩
    | succ => exact .localVar hu
  simpa only [sub_id] using ht.sub p

private theorem smallSort (Γ : Ctx) (hs : s ≠ Level.kind) :
    ∃ r, HasType Γ (.sort s) (.sort r) := by
  cases s with
  | prop => exact ⟨_, .prop⟩
  | type => exact ⟨_, .type⟩
  | kind => contradiction

private theorem motiveApp (hp : HasType Γ p (.pi .explicit a (.sort s)))
    (hx : HasType Γ x a) (hs : s ≠ .kind) : HasType Γ (.app p x) (.sort s) := by
  obtain ⟨_,h⟩ := smallSort (push Γ a) hs
  exact HasType.app h hp hx

/-- Subject reduction for a parallel contraction. For dependent application,
    the old range is formed at the original argument, not assumed equal to
    the new range. -/
theorem HasType.parallel (ht : HasType Γ t a) (r : Par t u) : HasType Γ u a := by
  induction ht generalizing u
  case localVar h => cases r; exact .localVar h
  case prop => cases r; exact .prop
  case type => cases r; exact .type
  case nat => cases r; exact .nat
  case lit => cases r; exact .lit
  case pi ha hm _ ia ib =>
    cases r with
    | pi p q => exact .pi (ia p) hm ((ib q).changeDomain ha p.red)
  case lam ha hm hb _ _ _ i => cases r with
    | lam p => exact .lam ha hm hb (i p)
  case app hb _ hx _ i j =>
    cases r with
    | app p q =>
      exact (HasType.app hb (i p) (j q)).conv (hb.instantiate hx)
        ⟨_, .same, ((Par.same _).instantiate q).red⟩
    | beta p q =>
      exact (beta_preserves (i (.lam p)) (j q) hb).conv (hb.instantiate hx)
        ⟨_, .same, ((Par.same _).instantiate q).red⟩
  case ann ha _ i j =>
    cases r with
    | strip p => exact j p
    | ann p q => exact (HasType.ann (i q) ((j p).reduce q.red)).conv ha ⟨_,.same,q.red⟩
  case eq i j k =>
    cases r with
    | eq p q r => exact .eq (i p) ((j q).reduce p.red) ((k r).reduce p.red)
  case refl ha hx hy c _ _ _ => cases r; exact .refl ha hx hy c
  case transport ha carrier hs _ hy hp _ _ ia ix iy ip ie iv =>
    cases r with
    | transport ra rx ry rp re rv =>
      have ha' := ia ra
      have carrier' := carrier.imp_right (fun e => ra.red.sort e)
      have f := (ip rp).reduce (.pi ra.red .same)
      have v := (iv rv).reduce (.app rp.red rx.red)
      have h := HasType.transport ha' carrier' hs ((ix rx).reduce ra.red) ((iy ry).reduce ra.red)
        f ((ie re).reduce (.eq ra.red rx.red ry.red)) v
      exact h.conv (motiveApp hp hy hs) ⟨_,.same,.app rp.red ry.red⟩
  case reduce p i => exact (i r).reduce p
  case conv ha p i _ => exact (i r).conv ha p

theorem preservation (ht : HasType Γ t a) (r : Red t u) : HasType Γ u a := by
  refine Red.sequence (P := fun x y => HasType Γ x a → HasType Γ y a) ?_ ?_ r ht
  · exact fun p h => h.parallel p
  · exact fun i j h => j (i h)

theorem WellFormed.lookup (hg : WellFormed Γ n) (p : Γ i = some a) :
    ∃ s, HasType Γ a (.sort s) := by
  induction hg generalizing i a with
  | nil => contradiction
  | bind _ h ih =>
    cases i with
    | zero => simp [push] at p; subst a; exact ⟨_,h.weaken _⟩
    | succ =>
      obtain ⟨_,q,rfl⟩ := Option.map_eq_some_iff.mp p
      obtain ⟨_,h⟩ := ih q
      exact ⟨_,h.weaken _⟩

theorem regularity (ht : HasType Γ t a) (hg : WellFormed Γ n) :
    a = .sort .kind ∨ ∃ s, HasType Γ a (.sort s) := by
  induction ht generalizing n
  case localVar h => exact .inr (hg.lookup h)
  case prop | nat => exact .inr ⟨_,.type⟩
  case type => exact .inl rfl
  case lit => exact .inr ⟨_,.nat⟩
  case pi _ _ s _ _ r _ _ _ _ _ =>
    by_cases e : product s r = .kind
    · exact .inl (congrArg Term.sort e)
    · exact .inr (smallSort _ e)
  case lam ha hm hb _ _ _ _ => exact .inr ⟨_,.pi ha hm hb⟩
  case app hb _ hx _ _ _ => exact .inr ⟨_,hb.instantiate hx⟩
  case ann ha _ _ _ => exact .inr ⟨_,ha⟩
  case eq => exact .inr ⟨_,.prop⟩
  case refl ha hx hy _ _ _ _ => exact .inr ⟨_,.eq ha hx hy⟩
  case transport hs _ hy hp _ _ _ _ _ _ _ _ => exact .inr ⟨_,motiveApp hp hy hs⟩
  case reduce p i =>
    rcases i hg with e | ⟨_,h⟩
    · exact .inl (p.sort e)
    · exact .inr ⟨_,preservation h p⟩
  case conv ha _ _ _ => exact .inr ⟨_,ha⟩

theorem check_preserved (h : check fuel depth Γ t a = true) :
    HasType Γ (normalize n t) a := preservation (check_sound h) (normalize_red _ _)

/-- Even a type hidden behind any convertible expression cannot be resized. -/
theorem no_resize (h : HasType Γ t (.sort s)) (e : Converts t (.sort .type)) : s = .kind := by
  obtain ⟨_,p,q⟩ := e
  rw [q.sort rfl] at p
  exact type_not_small (preservation h p)

theorem HasType.productParts (h : HasType Γ t u) (e : t = .pi m a b) :
    ∃ s r, HasType Γ a (.sort s) ∧ HasType (push Γ a) b (.sort r) ∧
      Admits m s ∧ Converts (.sort (product s r)) u := by
  induction h <;> try contradiction
  case pi ha hm hb _ _ => cases e; exact ⟨_,_,ha,hb,hm,_,.same,.same⟩
  case reduce p i =>
    obtain ⟨_,_,ha,hb,hm,c⟩ := i e
    exact ⟨_,_,ha,hb,hm,c.trans ⟨_,p,.same⟩⟩
  case conv p i _ =>
    obtain ⟨_,_,ha,hb,hm,c⟩ := i e
    exact ⟨_,_,ha,hb,hm,c.trans p⟩

theorem small_product (h : HasType Γ (.pi m a b) (.sort s)) (hs : s ≠ .kind) :
    ¬ Converts b (.sort .type) ∧ (Converts a (.sort .type) → s = .prop) := by
  obtain ⟨_,_,ha,hb,_,c⟩ := h.productParts rfl
  have bound := product_small (fun e => hs (c.levels.symm.trans e))
  refine ⟨fun e => bound.1 (no_resize hb e), fun e => ?_⟩
  rw [← c.levels, bound.2 (no_resize ha e)]
  simp [product]

end Naktam
