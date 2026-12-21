/- Structural definitions follow naturals.nk and arithmetic.nk. The erased
   nonzero argument is represented by the premise on the theorems. -/
namespace Naktam.Arithmetic

/-- The compact loop visits predecessors in increasing order. Ignoring
    the predecessor specializes this result to iteration. -/
theorem loop_rec (step : Nat → α → α) (z : α) (n : Nat) :
    (List.range n).foldl (fun acc i => step i acc) z =
      Nat.rec (motive := fun _ => α) z step n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.foldl_append, ih]; rfl

def add (x : Nat) : Nat → Nat
  | 0 => x
  | y+1 => (add x y).succ

def multiply (x : Nat) : Nat → Nat
  | 0 => 0
  | y+1 => add (multiply x y) x

def subtract : Nat → Nat → Nat
  | 0, _ => 0
  | x+1, 0 => x+1
  | x+1, y+1 => subtract x y

theorem add_correct (x y : Nat) : add x y = x + y := by
  induction y <;> simp_all [add, Nat.add_assoc]

theorem multiply_correct (x y : Nat) : multiply x y = x * y := by
  induction y <;> simp_all [multiply, add_correct, Nat.mul_succ]

theorem subtract_correct (x y : Nat) : subtract x y = if x > y then x-y else 0 := by
  induction x generalizing y <;> cases y <;> simp_all [subtract]

def quotient : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | x+1, n, 0 => (quotient x n (n-1)).succ
  | x+1, n, left+1 => quotient x n left

/-- Function-valued motives keep all trailing arguments inside the
    induction hypothesis. These are the four lowered arithmetic bodies. -/
theorem lower_add (x y : Nat) :
    Nat.rec (motive := fun _ => Nat) x (fun _ ih => ih.succ) y = add x y := by
  induction y <;> simp_all [add] <;> rfl

theorem lower_multiply (x y : Nat) :
    Nat.rec (motive := fun _ => Nat) 0 (fun _ ih => add ih x) y = multiply x y := by
  induction y <;> simp_all [multiply] <;> rfl

theorem lower_subtract (x y : Nat) :
    Nat.rec (motive := fun _ => Nat → Nat) (fun _ => 0)
      (fun k ih => fun | 0 => k+1 | n+1 => ih n) x y = subtract x y := by
  induction x generalizing y <;> cases y <;> simp_all [subtract] <;> rfl

theorem lower_quotient (x n left : Nat) :
    Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun _ _ => 0)
      (fun _ ih n => fun | 0 => (ih n (n-1)).succ | k+1 => ih n k) x n left =
      quotient x n left := by
  induction x generalizing left <;> cases left <;> simp_all [quotient] <;> rfl

private def groups (x n left : Nat) :=
  if x < left+1 then 0 else (x - (left+1)) / n + 1

private theorem reset (x : Nat) (hn : 0 < n) : groups x n (n-1) = x / n := by
  unfold groups
  rw [Nat.sub_add_cancel hn]
  split
  · exact (Nat.div_eq_of_lt (by assumption)).symm
  · exact (Nat.div_eq_sub_div hn (by omega)).symm

private theorem worker (x left : Nat) (hn : 0 < n) : quotient x n left = groups x n left := by
  induction x generalizing left with
  | zero => simp [quotient, groups]
  | succ x ih =>
    cases left with
    | zero => rw [quotient, ih, reset x hn]; simp [groups]
    | succ l => rw [quotient, ih]; simp [groups]

theorem divide_correct (x : Nat) (hn : 0 < n) : quotient x n (n-1) = x / n :=
  (worker _ _ hn).trans (reset x hn)

/-- All branches of core::compact::quotient including rejection of zero and
    countdowns greater than the divisor. -/
def compact (x n left : Nat) : Option Nat :=
  if n = 0 then none else
  let first := left+1
  some (if first = n then x / n else if x < first then 0 else (x-first) / n + 1)

theorem compact_correct (x n left : Nat) :
    compact x n left = if n = 0 then none else some (quotient x n left) := by
  by_cases hn : n = 0
  · simp [compact, hn]
  have hp : 0 < n := Nat.pos_of_ne_zero hn
  simp only [compact, hn, ↓reduceIte]
  by_cases h : left + 1 = n
  · rw [ite_eq_left h, show left = n - 1 by omega, divide_correct x hp]
  · rw [ite_eq_right h, worker x left hp]; rfl

inductive Operation where
  | add | subtract | multiply | quotient

/-- `none` as an operand is neutral, not a zero. Only the quotient proof
    slot may be skipped. Partial calls do not compute a literal. -/
def literal : Operation → List (Option Nat) → Option Nat
  | .add, [some x, some y] => some (x+y)
  | .subtract, [some x, some y] => some (if x > y then x-y else 0)
  | .multiply, [some x, some y] => some (x*y)
  | .quotient, [some x, some n, _, some k] => compact x n k
  | _, _ => none

def recursive : Operation → List (Option Nat) → Option Nat
  | .add, [some x, some y] => some (add x y)
  | .subtract, [some x, some y] => some (subtract x y)
  | .multiply, [some x, some y] => some (multiply x y)
  | .quotient, [some x, some n, _, some k] =>
    if n = 0 then none else some (quotient x n k)
  | _, _ => none

theorem literal_correct (op : Operation) (args : List (Option Nat)) :
    literal op args = recursive op args := by
  unfold literal recursive
  split <;> simp_all [add_correct, subtract_correct, multiply_correct, compact_correct]

end Naktam.Arithmetic
