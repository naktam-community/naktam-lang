namespace Naktam.Observations

/-- A deterministic judgment with adaptive reads. None is an observable miss;
    the result includes success/failure and all effects, not just a type. -/
inductive Query (K V R : Type) where
  | done : R → Query K V R
  | ask : K → (Option V → Query K V R) → Query K V R

variable {K V R : Type}

def run (env : K → Option V) : Query K V R → R
  | .done r => r
  | .ask k next => run env (next (env k))

def reads (env : K → Option V) : Query K V R → List K
  | .done _ => []
  | .ask k next => k :: reads env (next (env k))

/-- Only observations in the earlier execution need to be compared. -/
theorem rejoin (old now : K → Option V) (q : Query K V R)
    (same : ∀ k ∈ reads old q, old k = now k) : run now q = run old q := by
  induction q with
  | done => rfl
  | ask k next ih =>
    rw [reads] at same
    rw [run, run, ← same k (.head _)]
    exact ih _ fun a h => same a (List.mem_cons_of_mem _ h)

/-- A token denotes a fixed per-key value, including the seed's absences.
    The new sequence may freely change writers of unobserved keys. -/
theorem versions {T : Type} (value : K → T → Option V) (old now : K → T)
    (q : Query K V R)
    (same : ∀ k ∈ reads (fun i => value i (old i)) q, old k = now k) :
    run (fun i => value i (now i)) q = run (fun i => value i (old i)) q := by
  apply rejoin
  exact fun k h => congrArg (value k) (same k h)

end Naktam.Observations
