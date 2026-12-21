import Naktam.Checker
import Naktam.Preservation

namespace Naktam.Batch
open Term

/-- A signed definition. Outer slots, newest first, refer only to earlier
    declarations. A signature sees opaque dependencies. A proof or predicate
    body may use their implementations by transparent substitution. -/
structure Decl where
  ty : Term
  body : Term

def extend (σ : Sub) (v : Term) : Sub
  | 0 => v
  | i+1 => σ i

def install (σ : Sub) (d : Decl) := extend σ (.ann (d.body.sub σ) (d.ty.sub σ))

def context (Γ : Ctx) : List Decl → Ctx
  | [] => Γ
  | d :: ds => context (push Γ d.ty) ds

def values (σ : Sub) : List Decl → Sub
  | [] => σ
  | d :: ds => values (install σ d) ds

def predicate : Term → Bool
  | .pi _ _ b => predicate b
  | .sort .prop => true
  | _ => false

def replay (fuel depth : Nat) (Γ : Ctx) (σ : Sub) : List Decl → Bool
  | [] => true
  | d :: ds =>
    match (checker fuel depth).form fuel Γ d.ty with
    | none => false
    | some s => (s.val == .prop || predicate d.ty) &&
      check fuel depth empty (d.body.sub σ) (d.ty.sub σ) &&
      replay fuel depth (push Γ d.ty) (install σ d) ds

private theorem shifted (a : Term) : (shift a).sub (extend σ v) = a.sub σ := by
  rw [shift, sub_rename]; rfl

private theorem install_sound (h : Replaces Γ empty σ) (ha : HasType Γ d.ty (.sort s))
    (ht : HasType empty (d.body.sub σ) (d.ty.sub σ)) :
    Replaces (push Γ d.ty) empty (install σ d) := by
  intro i a e
  unfold install
  cases i with
  | zero =>
    simp [push] at e; subst a
    rw [shifted]
    exact .ann (ha.sub h) ht
  | succ i =>
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp e
    rw [shifted]
    exact h i b hb

/-- A successful batch yields both a well-formed opaque interface and a
    simultaneous, typed, closed implementation for every slot. -/
theorem sound (wf : WellFormed Γ n) (h : Replaces Γ empty σ)
    (ok : replay fuel depth Γ σ ds = true) :
    WellFormed (context Γ ds) (n + ds.length) ∧
    Replaces (context Γ ds) empty (values σ ds) := by
  induction ds generalizing Γ n σ with
  | nil => exact ⟨wf, h⟩
  | cons d ds ih =>
    rw [replay] at ok
    split at ok
    · contradiction
    next s _ =>
      simp only [Bool.and_eq_true] at ok
      have r := ih (.bind wf s.property) (install_sound h s.property (check_sound ok.1.2)) ok.2
      rw [context, values, List.length_cons, Nat.add_comm ds.length 1, ← Nat.add_assoc]
      exact r

/-- Clients need only the interface; substituting all hidden bodies
    preserves the client's dependent judgment. -/
theorem client (ok : replay fuel depth empty var ds = true)
    (useIt : check fuel' depth' (context empty ds) t a = true) :
    HasType empty (t.sub (values var ds)) (a.sub (values var ds)) := by
  have initial : Replaces empty empty var := fun _ _ e => nomatch e
  exact (check_sound useIt).sub (sound .nil initial ok).2

end Naktam.Batch
