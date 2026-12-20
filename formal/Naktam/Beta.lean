import Naktam.Preservation
import Naktam.Confluence

namespace Naktam
open Term

theorem Red.pi_parts (h : Red t u) (ht : t = .pi m a b) :
    ∃ c d, u = .pi m c d ∧ Red a c ∧ Red b d := by
  induction h generalizing a b <;> try contradiction
  case same => exact ⟨_,_,ht,.same,.same⟩
  case trans i j =>
    obtain ⟨_,_,e,p,q⟩ := i ht
    obtain ⟨_,_,f,r,s⟩ := j e
    exact ⟨_,_,f,p.trans r,q.trans s⟩
  case pi p q _ _ => cases ht; exact ⟨_,_,rfl,p,q⟩

theorem Converts.pi_parts (h : Converts (.pi m a b) (.pi n c d)) :
    m = n ∧ Converts a c ∧ Converts b d := by
  obtain ⟨_,p,q⟩ := h
  obtain ⟨_,_,rfl,i,j⟩ := p.pi_parts rfl
  obtain ⟨_,_,e,k,l⟩ := q.pi_parts rfl
  cases e; exact ⟨rfl, ⟨_,i,k⟩, ⟨_,j,l⟩⟩

theorem HasType.lambda (h : HasType Γ t u) (e : t = .lam body) :
    ∃ m a b s, HasType Γ a (.sort s) ∧ HasType (push Γ a) body b ∧ Converts (.pi m a b) u := by
  induction h <;> try contradiction
  case lam ha _ _ hb _ _ _ => cases e; exact ⟨_,_,_,_,ha,hb,_,.same,.same⟩
  case reduce p i =>
    obtain ⟨_,_,_,_,a,b,c⟩ := i e
    exact ⟨_,_,_,_,a,b,c.trans ⟨_,p,.same⟩⟩
  case conv p i _ =>
    obtain ⟨_,_,_,_,a,b,c⟩ := i e
    exact ⟨_,_,_,_,a,b,c.trans p⟩

/-- Beta at a formed range, including a function checked by conversion
    rather than necessarily introduced at the requested product. -/
theorem beta_preserves (hf : HasType Γ (.lam body) (.pi m a b))
    (hx : HasType Γ x a) (hb : HasType (push Γ a) b (.sort s)) :
    HasType Γ (instantiate body x) (instantiate b x) := by
  obtain ⟨_,_,_,_,ha,ht,h⟩ := hf.lambda rfl
  obtain ⟨_,⟨u,i,j⟩,q⟩ := h.pi_parts
  have arg := hx.conv ha ⟨u,j,i⟩
  exact (ht.instantiate arg).conv (hb.instantiate hx) (q.sub (single x))

theorem annotation_preserves (h : HasType Γ t a) (e : t = .ann x b) : HasType Γ x a := by
  induction h <;> try contradiction
  case ann hx _ _ => cases e; exact hx
  case reduce p i => exact (i e).reduce p
  case conv ha p i _ => exact (i e).conv ha p

end Naktam
