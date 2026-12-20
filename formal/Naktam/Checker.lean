import Naktam.Typing
import Naktam.Conversion

namespace Naktam
open Term

/-- Bidirectional replay. Each success carries a derivation, erased by Lean
    when running the checker. Neither proof search nor unification is needed. -/
structure Checker where
  infer (Γ : Ctx) (t : Term) : Option {a // HasType Γ t a}
  check (Γ : Ctx) (t a : Term) : Option (PLift (HasType Γ t a))

namespace Checker

def expose (fuel : Nat) (t a : Term) (h : HasType Γ t a) :
    {b // HasType Γ t b} := ⟨_, h.reduce (normalize_red fuel a)⟩

def form (c : Checker) (fuel : Nat) (Γ : Ctx) (a : Term) :
    Option {s // HasType Γ a (.sort s)} := do
  let ⟨u,h⟩ ← c.infer Γ a
  match expose fuel a u h with
  | ⟨.sort s, p⟩ => some ⟨s,p⟩
  | _ => none

private def domain (c : Checker) (fuel : Nat) (Γ : Ctx) (m : Mode) (a : Term) :
    Option {s // HasType Γ a (.sort s) ∧ Admits m s} := do
  let ⟨s,h⟩ ← c.form fuel Γ a
  if p : m ≠ .evidence ∨ s = .prop then
    return ⟨s,h, fun e => p.resolve_left (not_not_intro e)⟩
  else none

def synth (c : Checker) (fuel : Nat) (Γ : Ctx) (t : Term) :
    Option {a // HasType Γ t a} :=
  match t with
  | .var i =>
    match h : Γ i with
    | some a => some ⟨a,.localVar h⟩
    | none => none
  | .sort .prop => some ⟨_,.prop⟩
  | .sort .type => some ⟨_,.type⟩
  | .nat => some ⟨_,.nat⟩
  | .lit _ => some ⟨_,.lit⟩
  | .pi m a b => do
    let ⟨_,ha,hm⟩ ← c.domain fuel Γ m a
    let ⟨_,hb⟩ ← c.form fuel (push Γ a) b
    return ⟨_,.pi ha hm hb⟩
  | .app (.lam b) x => do
    let ⟨a,hx⟩ ← c.infer Γ x
    let ⟨_,ha⟩ ← c.form fuel Γ a
    let ⟨u,hb⟩ ← c.infer (push Γ a) b
    let ⟨_,hu⟩ ← c.form fuel (push Γ a) u
    have hm (s) : Admits .explicit s := fun h => nomatch h
    return ⟨_,.app hu (.lam ha (hm _) hu hb) hx⟩
  | .app f x => do
    let ⟨u,h⟩ ← c.infer Γ f
    match expose fuel f u h with
    | ⟨.pi _ a b,hf⟩ =>
      let ⟨_,hb⟩ ← c.form fuel (push Γ a) b
      let hx ← c.check Γ x a
      return ⟨_,.app hb hf hx.down⟩
    | _ => none
  | .ann x a => do
    let ⟨_,ha⟩ ← c.form fuel Γ a
    let hx ← c.check Γ x a
    return ⟨a,.ann ha hx.down⟩
  | .eq a x y => do
    let ⟨_,ha⟩ ← c.form fuel Γ a
    let hx ← c.check Γ x a
    let hy ← c.check Γ y a
    return ⟨_,.eq ha hx.down hy.down⟩
  | .transport s a x y p e v => do
    let ⟨r,ha⟩ ← c.form fuel Γ a
    if h : ((s = .prop ∨ r = .type) ∨ a = .sort .type) ∧ s ≠ .kind then
      let hx ← c.check Γ x a
      let hy ← c.check Γ y a
      let hp ← c.check Γ p (.pi .explicit a (.sort s))
      let he ← c.check Γ e (.eq a x y)
      let hv ← c.check Γ v (.app p x)
      return ⟨_,.transport ha h.1 h.2 hx.down hy.down hp.down he.down hv.down⟩
    else none
  | .sort .kind | .lam _ | .refl => none

/-- Introduction forms are checked against exposed targets. Reflexivity
    rechecks both endpoints; a syntactically equal ill-typed pair is not enough. -/
private def against (c : Checker) (fuel : Nat) (Γ : Ctx) (t a : Term) :
    Option (PLift (HasType Γ t a)) :=
  match t, a with
  | .lam t, .pi m a b => do
    let ⟨_,ha,hm⟩ ← c.domain fuel Γ m a
    let ⟨_,hb⟩ ← c.form fuel (push Γ a) b
    let ht ← c.check (push Γ a) t b
    return ⟨.lam ha hm hb ht.down⟩
  | .refl, .eq a x y => do
    let ⟨_,ha⟩ ← c.form fuel Γ a
    let hx ← c.check Γ x a
    let hy ← c.check Γ y a
    if h : convertible fuel x y then
      return ⟨.refl ha hx.down hy.down (conversion_sound h)⟩
    else none
  | t, a => do
    let ⟨u,h⟩ ← c.infer Γ t
    if e : normalize fuel u = a then return ⟨e ▸ h.reduce (normalize_red fuel u)⟩
    else none

def verify (c : Checker) (fuel : Nat) (Γ : Ctx) (t a : Term) :
    Option (PLift (HasType Γ t a)) := do
  let ht ← c.against fuel Γ t (normalize fuel a)
  if h : normalize fuel a = a then return ⟨h ▸ ht.down⟩
  else
    let ⟨_,ha⟩ ← c.form fuel Γ a
    return ⟨.conv ht.down ha ⟨_,.same,normalize_red fuel a⟩⟩

end Checker

def checker (fuel : Nat) : Nat → Checker
  | 0 => ⟨fun _ _ => none, fun _ _ _ => none⟩
  | n+1 =>
    let c := checker fuel n
    ⟨c.synth fuel, c.verify fuel⟩

def check (fuel depth : Nat) (Γ : Ctx) (t a : Term) : Bool :=
  ((checker fuel depth).check Γ t a).isSome

theorem check_sound (h : check fuel depth Γ t a = true) : HasType Γ t a := by
  obtain ⟨p,_⟩ := Option.isSome_iff_exists.mp h
  exact p.down

theorem check_closed (h : check fuel depth empty t a = true) : Scoped 0 t ∧ Scoped 0 a :=
  (check_sound h).scoped WellFormed.nil.bounded

end Naktam
