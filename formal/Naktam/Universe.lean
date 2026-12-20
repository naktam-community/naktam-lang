import Naktam.Confluence
import Naktam.Typing

namespace Naktam
open Term

theorem Red.sort (h : Red t u) (e : t = .sort s) : u = .sort s := by
  induction h <;> try contradiction
  case same => exact e
  case trans i j => exact j (i e)

theorem Converts.levels (h : Converts (.sort s) (.sort r)) : s = r := by
  obtain ⟨_, p, q⟩ := h
  exact Term.sort.inj ((p.sort rfl).symm.trans (q.sort rfl))

theorem HasType.classifier (h : HasType Γ t a) (e : t = .sort s) :
    (s = .prop ∧ Converts (.sort .type) a) ∨ (s = .type ∧ Converts (.sort .kind) a) := by
  induction h <;> try contradiction
  case prop => exact .inl ⟨(Term.sort.inj e).symm, _, .same, .same⟩
  case type => exact .inr ⟨(Term.sort.inj e).symm, _, .same, .same⟩
  case reduce r i =>
    rcases i e with ⟨p,q⟩ | ⟨p,q⟩
    · exact .inl ⟨p, q.trans ⟨_, r, .same⟩⟩
    · exact .inr ⟨p, q.trans ⟨_, r, .same⟩⟩
  case conv r i _ =>
    rcases i e with ⟨p,q⟩ | ⟨p,q⟩
    · exact .inl ⟨p, q.trans r⟩
    · exact .inr ⟨p, q.trans r⟩

theorem kind_not_first_class : ¬ HasType Γ (.sort .kind) a := by
  intro h; rcases h.classifier rfl with ⟨p,_⟩ | ⟨p,_⟩ <;> contradiction

theorem type_not_small (h : HasType Γ (.sort .type) (.sort s)) : s = .kind := by
  rcases h.classifier rfl with ⟨p,_⟩ | ⟨_,q⟩
  · contradiction
  · exact q.levels.symm

theorem product_small (h : product s r ≠ .kind) :
    r ≠ .kind ∧ (s = .kind → r = .prop) := by
  cases s <;> cases r <;> simp_all [product]

end Naktam
