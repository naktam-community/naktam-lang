/- Locals count binders outwards, starting at zero. In particular even an
   anonymous arrow shifts the surrounding variables in its codomain. -/
namespace Naktam

inductive Level where
  | prop | type | kind
  deriving DecidableEq, Repr

inductive Mode where
  | explicit | implicit | evidence
  deriving DecidableEq, Repr

inductive Term where
  | var (i : Nat)
  | sort (s : Level)
  | nat
  | lit (n : Nat)
  | pi (m : Mode) (domain body : Term)
  | lam (body : Term)
  | app (fn arg : Term)
  | ann (value ty : Term)
  | eq (carrier lhs rhs : Term)
  | refl
  | transport (s : Level) (carrier lhs rhs motive witness value : Term)
  deriving DecidableEq, Repr

namespace Term
abbrev Ren := Nat → Nat
abbrev Sub := Nat → Term

def up (ρ : Ren) : Ren
  | 0 => 0
  | i+1 => ρ i + 1

def rename (ρ : Ren) : Term → Term
  | var i => var (ρ i)
  | pi m a b => pi m (rename ρ a) (rename (up ρ) b)
  | lam b => lam (rename (up ρ) b)
  | app f x => app (rename ρ f) (rename ρ x)
  | ann x a => ann (rename ρ x) (rename ρ a)
  | eq a x y => eq (rename ρ a) (rename ρ x) (rename ρ y)
  | transport s a x y p e v => transport s (rename ρ a) (rename ρ x) (rename ρ y)
      (rename ρ p) (rename ρ e) (rename ρ v)
  | t => t

abbrev shift := rename Nat.succ

def lift (σ : Sub) : Sub
  | 0 => var 0
  | i+1 => shift (σ i)

def sub (σ : Sub) : Term → Term
  | var i => σ i
  | pi m a b => pi m (sub σ a) (sub (lift σ) b)
  | lam b => lam (sub (lift σ) b)
  | app f x => app (sub σ f) (sub σ x)
  | ann x a => ann (sub σ x) (sub σ a)
  | eq a x y => eq (sub σ a) (sub σ x) (sub σ y)
  | transport s a x y p e v => transport s (sub σ a) (sub σ x) (sub σ y)
      (sub σ p) (sub σ e) (sub σ v)
  | t => t

def single (x : Term) : Sub
  | 0 => x
  | i+1 => var i

abbrev instantiate (body x : Term) := sub (single x) body

/-- Every variable occurrence refers to a binder or an input slot. -/
def Scoped (n : Nat) : Term → Prop
  | var i => i < n
  | pi _ a b => Scoped n a ∧ Scoped (n+1) b
  | lam b => Scoped (n+1) b
  | app f x | ann f x => Scoped n f ∧ Scoped n x
  | eq a x y => Scoped n a ∧ Scoped n x ∧ Scoped n y
  | transport _ a x y p e v => Scoped n a ∧ Scoped n x ∧ Scoped n y ∧
      Scoped n p ∧ Scoped n e ∧ Scoped n v
  | _ => True

end Term
end Naktam
