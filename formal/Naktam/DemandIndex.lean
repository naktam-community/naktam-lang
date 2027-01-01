import Naktam.DeclarationDemands

namespace Naktam.DemandIndex
open Observations Demand

variable {I K V R : Type} {old now : K → Option V}

/-- The bucket may select any previously observed input. Neither the index
    nor the presence of an entry is evidence that its trace applies. -/
theorem selected (query : I → Query K V (R × List Visit)) (input saved : I)
    (depth fuel : Nat) (exactInput : saved = input)
    (same : ∀ k ∈ reads old (query saved), old k = now k)
    (room : depth + peak (Observations.run old (query saved)).2 < 96)
    (slack : spent (Observations.run old (query saved)).2 < fuel) :
    ((Observations.run now (query input)).1,
      Demand.run depth (Observations.run now (query input)).2 fuel,
      reads now (query input)) =
    ((Observations.run old (query saved)).1,
      some (fuel - spent (Observations.run old (query saved)).2),
      reads old (query saved)) := by
  subst input
  exact DeclarationDemands.reuse _ depth fuel same room slack

/-- A lookup returning an unrelated colliding key follows the same path
    as no candidate. No injectivity assumption about the selector. -/
def attempt [DecidableEq I] (lookup : I → Option (I × R)) (input : I)
    (fresh : R) : R :=
  match lookup input with
  | some (key, value) => if key = input then value else fresh
  | none => fresh

theorem independent [DecidableEq I] (lookup : I → Option (I × R)) (eval : I → R)
    (valid : ∀ i v, lookup i = some (i, v) → v = eval i) (input : I) :
    attempt lookup input (eval input) = eval input := by
  unfold attempt
  split
  next key v h =>
    split
    next eq => subst key; exact valid input v h
    next => rfl
  next => rfl

end Naktam.DemandIndex
