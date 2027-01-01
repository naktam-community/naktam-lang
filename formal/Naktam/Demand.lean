namespace Naktam.Demand

/-- A fixed environment and mode have already selected the ordinary steps.
Each step tests depth and positive fuel; even a zero-cost step can test both.
A cutoff or effect outside this model is not a reusable trace. -/
structure Visit where
  offset : Nat
  cost : Nat

def spent : List Visit → Nat
  | [] => 0
  | v :: vs => v.cost + spent vs

def peak : List Visit → Nat
  | [] => 0
  | v :: vs => max v.offset (peak vs)

def run (depth : Nat) : List Visit → Nat → Option Nat
  | [], fuel => some fuel
  | v :: vs, fuel =>
    if depth + v.offset < 96 ∧ v.cost < fuel then run depth vs (fuel - v.cost)
    else none

theorem replay (vs : List Visit) (depth fuel : Nat)
    (room : depth + peak vs < 96) (slack : spent vs < fuel) :
    run depth vs fuel = some (fuel - spent vs) := by
  induction vs generalizing fuel with
  | nil => simp [run, spent]
  | cons v vs ih =>
    simp only [peak, spent] at room slack ⊢
    have here := Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.le_max_left _ _) depth) room
    have below := Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.le_max_right _ _) depth) room
    have enough := Nat.lt_of_le_of_lt (Nat.le_add_right v.cost (spent vs)) slack
    have rest : spent vs < fuel - v.cost := by omega
    rw [run, ite_eq_left ⟨here, enough⟩, ih _ below rest, Nat.sub_sub]

/-- Reusing a child must account for its deepest visit in a parent. -/
theorem nested (vs : List Visit) (parent child : Nat) (le : parent ≤ child) :
    parent + (child - parent + peak vs) = child + peak vs := by omega

/-- Reuse also preserves the exact remaining budget for any continuation. -/
theorem resume {α : Type} (vs : List Visit) (depth fuel : Nat)
    (room : depth + peak vs < 96) (slack : spent vs < fuel)
    (next : Nat → Option α) :
    (run depth vs fuel).bind next = next (fuel - spent vs) := by
  rw [replay vs depth fuel room slack]
  rfl

end Naktam.Demand
