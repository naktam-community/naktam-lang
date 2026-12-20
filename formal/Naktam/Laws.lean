import Naktam.Arithmetic

namespace Naktam.Arithmetic

/-- Open arithmetic before evaluating unknown operands. The separate
    simplifier may use the six equations from natural-laws.nk. -/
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
  | .times (.lit 1) b => b
  | .times a (.lit 1) => a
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

namespace Naktam.Arithmetic.Expr

/-- Elaborating from one index to another first transports along the laws
    on the inferred side, then back along the laws on the expected side.
    The common intermediate index must agree; no resizing or injectivity
    of the family is required. -/
def transportIndex (P : Nat → Sort u) (ρ : Nat → Nat) (a b : Expr)
    (h : eval ρ (simplify a) = eval ρ (simplify b)) (x : P (eval ρ a)) : P (eval ρ b) :=
  simplify_sound ρ b ▸ (show P (eval ρ (simplify b)) from
    h ▸ (show P (eval ρ (simplify a)) from (simplify_sound ρ a).symm ▸ x))

theorem transportIndex_roundtrip (P : Nat → Sort u) (ρ : Nat → Nat) (a b : Expr)
    (h : eval ρ (simplify a) = eval ρ (simplify b)) (x : P (eval ρ a)) :
    transportIndex P ρ b a h.symm (transportIndex P ρ a b h x) = x := by
  have back {i j : Nat} (e : i = j) (v : P i) :
      (e.symm ▸ (show P j from e ▸ v) : P i) = v := by cases e; rfl
  unfold transportIndex
  rw [back, back]
  exact back (simplify_sound ρ a).symm x

end Naktam.Arithmetic.Expr

namespace Naktam.Arithmetic.Expr

/-- Expose just one constructor. An open successor is represented by the
    compact offset `x + 1`; a neutral operand need not be a variable. -/
inductive View where
  | zero
  | succ (pred : Expr)
  | neutral (term : Expr)

def View.term : View → Expr
  | .zero => .lit 0
  | .succ x => .plus x (.lit 1)
  | .neutral x => x

inductive Op where
  | add | multiply | subtract

def Op.apply : Op → Expr → Expr → Expr
  | .add => .plus
  | .multiply => .times
  | .subtract => .minus

/-- One computational step, not a propositional simplification. Returning
    none keeps the named application, including `n - 0` for neutral n. -/
def step : Op → View → View → Option Expr
  | .add, x, .zero => some x.term
  | .add, x, .succ y => some (.plus (.plus x.term y) (.lit 1))
  | .multiply, _, .zero => some (.lit 0)
  | .multiply, x, .succ y => some (.plus (.times x.term y) x.term)
  | .subtract, .zero, _ => some (.lit 0)
  | .subtract, .succ x, .zero => some (.plus x (.lit 1))
  | .subtract, .succ x, .succ y => some (.minus x y)
  | _, _, _ => none

theorem step_sound (ρ : Nat → Nat) (op : Op) (x y : View) (r : Expr)
    (h : step op x y = some r) : eval ρ r = eval ρ (op.apply x.term y.term) := by
  cases op <;> cases x <;> cases y <;> simp [step] at h <;> subst r <;> rfl

end Naktam.Arithmetic.Expr
