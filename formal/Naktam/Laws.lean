import Naktam.Arithmetic

namespace Naktam.Arithmetic

/-- Open arithmetic before evaluating unknown operands. The separate
    simplifier may use the four equations from natural-laws.nk. -/
inductive Expr where
  | var (i : Nat)
  | lit (n : Nat)
  | plus (x y : Expr)
  | times (x y : Expr)
  | minus (x y : Expr)
  deriving DecidableEq

namespace Expr

def eval (ρ : Nat → Nat) : Expr → Nat
  | .var i => ρ i
  | .lit n => n
  | .plus a b => add (eval ρ a) (eval ρ b)
  | .times a b => multiply (eval ρ a) (eval ρ b)
  | .minus a b => subtract (eval ρ a) (eval ρ b)

def rewrite : Expr → Expr
  | .plus (.lit 0) b => b
  | .times (.lit 0) _ => .lit 0
  | .minus a (.lit 0) => a
  | .minus a b => if a = b then .lit 0 else .minus a b
  | t => t

/-- This is semantic equality for every assignment, not a rule of Red. -/
theorem rewrite_sound (ρ : Nat → Nat) (t : Expr) : eval ρ (rewrite t) = eval ρ t := by
  unfold rewrite
  split <;> simp [eval, add_correct, multiply_correct, subtract_correct]
  split <;> simp_all [eval, subtract_correct]

def simplify : Expr → Expr
  | .plus a b => rewrite (.plus (simplify a) (simplify b))
  | .times a b => rewrite (.times (simplify a) (simplify b))
  | .minus a b => rewrite (.minus (simplify a) (simplify b))
  | t => t

theorem simplify_sound (ρ : Nat → Nat) (t : Expr) : eval ρ (simplify t) = eval ρ t := by
  induction t <;> simp_all [simplify, rewrite_sound, eval]

end Expr
end Naktam.Arithmetic
