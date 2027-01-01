import Naktam.Observations

namespace Naktam.InertHeads
open Observations

/-- The prediction read missed before the arguments. In the same environment,
    repeating it afterwards selects the same dispatch and contributes no new
    dependency. `between` includes all dependencies of the arguments. -/
theorem miss {K V R : Type} (env : K → Option V) (key : K) (h : env key = none)
    (between : List K) (dispatch : Option V → Query K V R) :
    run env (.ask key dispatch) = run env (dispatch none) ∧
    ∀ k, k ∈ key :: (between ++ reads env (.ask key dispatch)) ↔
         k ∈ key :: (between ++ reads env (dispatch none)) := by
  simp only [run, reads, h, List.mem_cons, List.mem_append]
  refine ⟨trivial, fun _ => ⟨?_, ?_⟩⟩
  · rintro (h | h | h | h)
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inl h
    · exact .inr (.inr h)
  · rintro (h | h | h)
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inr h))

/-- Both the cutoff and non-cutoff visits to an inert leaf return the same
    syntax, spend no steps and report the depth of the visit. -/
theorem visit {T R : Type} (head : T) (steps depth peak : Nat)
    (next : T → Nat → Nat → R) :
    (if depth ≥ 96 ∨ steps = 0 then next head steps (max peak depth)
     else next head (steps - 0) (max peak depth)) =
      next head steps (max peak depth) := by simp

end Naktam.InertHeads
