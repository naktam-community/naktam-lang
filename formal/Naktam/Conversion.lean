import Naktam.Confluence

namespace Naktam

/-- A bounded number of complete developments. Exhaustion does not identify
    the residual terms: they must still agree syntactically. -/
def normalize : Nat → Term → Term
  | 0, t => t
  | n+1, t =>
    let u := develop t
    if t = u then t else normalize n u

theorem normalize_red (n : Nat) (t : Term) : Red t (normalize n t) := by
  induction n generalizing t with
  | zero => exact .same
  | succ n ih =>
    simp only [normalize]; split
    · exact .same
    · exact .trans (Par.same t).triangle.red (ih _)

def convertible (n : Nat) (a b : Term) := decide (normalize n a = normalize n b)

theorem conversion_sound (h : convertible n a b = true) : Converts a b := by
  have e : normalize n a = normalize n b := of_decide_eq_true h
  exact ⟨_, normalize_red n a, e.symm ▸ normalize_red n b⟩

/-- Replacing either side by a reduct preserves and reflects the logical
    relation. The reduction premises are obligations, not a license for
    arbitrary shortcuts. This does not assert equal fuel consumption. -/
theorem Converts.after_steps (left : Red a a') (right : Red b b') :
    Converts a' b' ↔ Converts a b := by
  constructor
  · rintro ⟨u, l, r⟩
    exact ⟨u, left.trans l, right.trans r⟩
  · intro h
    have l : Converts a' a := ⟨_, .same, left⟩
    have r : Converts b b' := ⟨_, right, .same⟩
    exact (l.trans h).trans r

end Naktam
