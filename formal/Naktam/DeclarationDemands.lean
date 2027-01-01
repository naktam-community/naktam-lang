import Naktam.Observations
import Naktam.Demand

namespace Naktam.DeclarationDemands
open Observations Demand

variable {K V R : Type} {old now : K → Option V}

/-- A repeated observation within a fixed header cannot introduce a new
    dependency, even when an earlier lookup returned none. -/
theorem same_reads (q : Query K V R)
    (same : ∀ k ∈ reads old q, old k = now k) : reads now q = reads old q := by
  induction q with
  | done => rfl
  | ask k next ih =>
    rw [reads] at same
    rw [reads, reads, ← same k (.head _)]
    exact congrArg (k :: ·) (ih _ fun a h => same a (List.mem_cons_of_mem _ h))

/-- Two calls may have different budgets. Equal answers on the original
    dependencies select the same result and trace. Replay the charge at
    the *new* depth and fuel, not the original call's remaining budget. -/
theorem reuse (q : Query K V (R × List Visit)) (depth fuel : Nat)
    (same : ∀ k ∈ reads old q, old k = now k)
    (room : depth + peak (Observations.run old q).2 < 96)
    (slack : spent (Observations.run old q).2 < fuel) :
    ((Observations.run now q).1, Demand.run depth (Observations.run now q).2 fuel,
      reads now q) =
    ((Observations.run old q).1, some (fuel - spent (Observations.run old q).2),
      reads old q) := by
  rw [rejoin old now q same, same_reads q same, replay _ depth fuel room slack]

end Naktam.DeclarationDemands
