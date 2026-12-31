import Naktam.Observations

namespace Naktam.FreshSupply

/-- Submitted identifiers and private allocations inhabit disjoint ranges.
    Private allocation zero is the first ID strictly above the reservation. -/
inductive Name where
  | fixed (id : Nat)
  | fresh (index : Nat)

def encode (base : Nat) : Name → Nat
  | .fixed i => i
  | .fresh k => base + k + 1

def Fits (base : Nat) : Name → Prop
  | .fixed i => i ≤ base
  | .fresh _ => True

/-- Includes equality and ordering of scoped map keys, not just freshness. -/
theorem compare (a b : Nat) (x y : Name)
    (xa : Fits a x) (xb : Fits b x) (ya : Fits a y) (yb : Fits b y) :
    (encode a x == encode a y) = (encode b x == encode b y) ∧
    (decide (encode a x < encode a y)) = (decide (encode b x < encode b y)) := by
  have gap {i k base : Nat} (h : i ≤ base) : i < base + k + 1 :=
    Nat.lt_succ_of_le (Nat.le_trans h (Nat.le_add_right base k))
  constructor <;> apply Bool.eq_iff_iff.mpr <;>
    simp only [beq_iff_eq, decide_eq_true_eq] <;> cases x <;> cases y <;>
    simp only [Fits, encode] at *
  · exact iff_of_false (Nat.ne_of_lt (gap xa)) (Nat.ne_of_lt (gap xb))
  · exact iff_of_false (Nat.ne_of_gt (gap ya)) (Nat.ne_of_gt (gap yb))
  · simp only [Nat.succ.injEq, Nat.add_left_cancel_iff]
  · exact iff_of_true (gap xa) (gap xb)
  · exact iff_of_false (Nat.not_lt_of_ge (Nat.le_of_lt (gap ya)))
      (Nat.not_lt_of_ge (Nat.le_of_lt (gap yb)))
  · simp only [Nat.succ_lt_succ_iff, Nat.add_lt_add_iff_left]

/-- Both supplies advance by the same number of allocations. No intermediate
    reserve check can distinguish the bases within this bound. -/
theorem advance (a b start count limit : Nat)
    (ha : a + (start + count) ≤ limit) (hb : b + (start + count) ≤ limit)
    (i : Nat) (hi : i ≤ count) :
    a + start + i ≤ limit ∧ b + start + i ≤ limit ∧
    (a + start + i - a) = (b + start + i - b) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_left hi start) a) ha
  · rw [Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_left hi start) b) hb
  · rw [Nat.add_assoc, Nat.add_assoc, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]

/-- Branches depending on fresh identity tests and earlier bindings have
    the same outcome in both runs. The result uses relative names. -/
inductive Test (K : Type) (a b : Nat) where
  | binding (key : K)
  | localId (x y : Name) (xa : Fits a x) (xb : Fits b x)
      (ya : Fits a y) (yb : Fits b y) (order : Bool)

variable {K V R : Type} {a b : Nat}

def answer (base : Nat) (env : K → Option V) : Test K a b → Option (Sum V Bool)
  | .binding k => (env k).map Sum.inl
  | .localId x y _ _ _ _ order => some (.inr (if order then decide (encode base x < encode base y)
      else encode base x == encode base y))

theorem resume (old now : K → Option V)
    (q : Observations.Query (Test K a b) (Sum V Bool) R)
    (same : ∀ k, Test.binding k ∈ Observations.reads (answer a old) q → old k = now k) :
    Observations.run (answer b now) q = Observations.run (answer a old) q := by
  apply Observations.rejoin
  intro key h
  cases key with
  | binding k => rw [answer, answer, same k h]
  | localId x y xa xb ya yb order =>
    obtain ⟨eq, lt⟩ := compare a b x y xa xb ya yb
    cases order <;> simp only [answer, eq, lt]

end Naktam.FreshSupply
