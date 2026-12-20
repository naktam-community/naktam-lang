import Naktam.Checker
import Naktam.Preservation

namespace Naktam
open Term

/-- Proof trees need no predicate-specific validation. Local references use
    de Bruijn slots, not names. Generic theorem applications are expanded
    into terms; the caller cannot postulate a theorem by providing its type. -/
inductive Evidence where
  | refl
  | slot (i : Nat)
  | subst (left : Bool) (witness payload : Evidence)
  | term (proof : Term)

namespace Evidence

private def infer (c : Checker) (fuel : Nat) (Γ : Ctx) (t : Term) : Option Term := do
  let ⟨a,_⟩ ← c.infer Γ t
  return normalize fuel a

def motive (left : Bool) (a fixed : Term) : Term :=
  .lam (if left then Term.eq (shift a) (.var 0) (shift fixed)
    else Term.eq (shift a) (shift fixed) (.var 0))

/-- Invert a previously typed endpoint, even if its normal form would no
    longer synthesize a type. No smallness assumption is needed to build
    the family; computational transport still has its separate restriction. -/
theorem motive_typed (ha : HasType Γ a (.sort r)) (hx : HasType Γ x a) :
    HasType Γ (motive left a x) (.pi .explicit a (.sort .prop)) := by
  apply HasType.lam ha (by intro h; contradiction) HasType.prop
  have v : HasType (push Γ a) (.var 0) (shift a) := .localVar rfl
  cases left
  · exact .eq (ha.weaken a) (hx.weaken a) v
  · exact .eq (ha.weaken a) v (hx.weaken a)

/-- Specialization used by symmetry and transitivity. No resizing premise
    is needed, even when r is kind or prop. The payload still has to inhabit
    the actual motive at the starting endpoint. -/
theorem subst_typed (ha : HasType Γ a (.sort r)) (hx : HasType Γ x a)
    (hy : HasType Γ y a) (hf : HasType Γ fixed a) (he : HasType Γ e (.eq a x y))
    (hv : HasType Γ v (.app (motive left a fixed) x)) :
    HasType Γ (.transport .prop a x y (motive left a fixed) e v)
      (.app (motive left a fixed) y) :=
  .transport ha (.inl (.inl rfl)) (by decide) hx hy (motive_typed ha hf) he hv

/-- Reconstruct the fixed endpoint, including the reflexive payload used
    for symmetry. This expansion can fail and is not trusted for typing. -/
def expand (c : Checker) (fuel : Nat) (Γ : Ctx) : Evidence → Option Term
  | .refl => some .refl
  | .slot i => some (.var i)
  | .term t => some t
  | .subst left eqn payload => do
    let e ← expand c fuel Γ eqn
    let .eq a x y ← infer c fuel Γ e | none
    let v ← expand c fuel Γ payload
    let fixed ← match v with
      | .refl => some x
      | _ => do
        let .eq _ u w ← infer c fuel Γ v | none
        return if left then w else u
    return .transport .prop a x y (motive left a fixed) e v

def replay (fuel depth : Nat) (Γ : Ctx) (goal : Term) (cert : Evidence) : Option Term := do
  let c := checker fuel depth
  let t ← expand c fuel Γ cert
  if check fuel depth Γ goal (.sort .prop) && check fuel depth Γ t goal then some t else none

theorem sound (h : replay fuel depth Γ goal cert = some t) :
    HasType Γ goal (.sort .prop) ∧ HasType Γ t goal := by
  simp [replay, Option.bind_eq_some_iff] at h
  exact ⟨check_sound h.2.1, check_sound h.2.2⟩

/-- A run of sealed applications after specializing each theorem at its
    value arguments and side premises. The remaining arrow is nondependent:
    replay can carry just the previous proposition instead of its witness. -/
structure Step where
  fn : Term
  domain : Term
  result : Term
  mode : Mode

def applyRun : List Step → Term → Term
  | [], p => p
  | s :: ss, p => applyRun ss (.app s.fn p)

/-- Streaming checks never inspect a previous proof. Conversion and checking
    the theorem itself remain obligations in the ambient context. -/
inductive Run (Γ : Ctx) : List Step → Term → Term → Prop where
  | nil : Run Γ [] a a
  | cons : HasType Γ s.domain (.sort .prop) → Converts a s.domain →
      HasType Γ s.fn (.pi s.mode s.domain (shift s.result)) →
      HasType (push Γ s.domain) (shift s.result) (.sort .prop) →
      Run Γ ss s.result b → Run Γ (s :: ss) a b

theorem Run.expand (run : Run Γ ss a b) (proof : HasType Γ p a) :
    HasType Γ (applyRun ss p) b := by
  induction run generalizing p with
  | nil => exact proof
  | cons dom conv fn range _ ih =>
    apply ih
    simpa using HasType.app range fn (.conv proof dom conv)

/-- The same run with every intermediate witness retained. -/
inductive Trace (Γ : Ctx) : List Step → Term → Term → Term → Prop where
  | nil : HasType Γ p a → Trace Γ [] p a a
  | cons : HasType Γ p a → HasType Γ s.domain (.sort .prop) → Converts a s.domain →
      HasType Γ s.fn (.pi s.mode s.domain (shift s.result)) →
      HasType (push Γ s.domain) (shift s.result) (.sort .prop) →
      Trace Γ ss (.app s.fn p) s.result b → Trace Γ (s :: ss) p a b

theorem trace_iff : Trace Γ ss p a b ↔ HasType Γ p a ∧ Run Γ ss a b := by
  constructor
  · intro trace
    induction trace with
    | nil hp => exact ⟨hp,.nil⟩
    | cons hp hd hc hf hr _ ih => exact ⟨hp,.cons hd hc hf hr ih.2⟩
  · rintro ⟨hp,run⟩
    induction run generalizing p with
    | nil => exact .nil hp
    | cons hd hc hf hr _ ih =>
      refine .cons hp hd hc hf hr (ih ?_)
      simpa using HasType.app hr hf (.conv hp hd hc)

end Evidence
end Naktam
