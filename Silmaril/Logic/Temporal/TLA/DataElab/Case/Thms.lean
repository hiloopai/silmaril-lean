module

public import Silmaril.Logic.Temporal.TLA.DataElab.Semantics

/-! Value equations for CASE under a fixed Boolean and choice interpretation. -/

public section

namespace Silmaril.Logic.Temporal.TLA.DataElab.Booleans

universe u

variable {V : Type u} (B : Booleans V) (choice : Data.ChoicePolicy V)
  {arms : List (V × V)} {other : Option V}

/-- With Boolean guards and at least one true arm, choice sees every
eligible result value. -/
theorem evalCase_eq_choose (guards : ∀ arm ∈ arms, B.IsBoolean arm.1)
    (hasTrue : ∃ value, (B.trueValue, value) ∈ arms) :
    B.evalCase choice arms other = choice.choose (fun value => (B.trueValue, value) ∈ arms) := by
  simp only [evalCase, ite_eq_left guards, ite_eq_left hasTrue]

theorem evalCase_mem (guards : ∀ arm ∈ arms, B.IsBoolean arm.1)
    (hasTrue : ∃ value, (B.trueValue, value) ∈ arms) :
    (B.trueValue, B.evalCase choice arms other) ∈ arms := by
  rw [evalCase_eq_choose B choice guards hasTrue]
  exact choice.witness hasTrue

/-- For Boolean guards with no true arm, the result is OTHER when supplied
and the model's empty choice otherwise. -/
theorem evalCase_no_true (guards : ∀ arm ∈ arms, B.IsBoolean arm.1)
    (noTrue : ¬ ∃ value, (B.trueValue, value) ∈ arms) :
    B.evalCase choice arms other = other.getD choice.noWitness := by
  simp only [evalCase, ite_eq_left guards, ite_eq_right noTrue]

theorem evalCase_invalid (illTyped : ¬ ∀ arm ∈ arms, B.IsBoolean arm.1) :
    B.evalCase choice arms other = B.invalid .caseGuards (arms.map Prod.fst) := by
  simp only [evalCase, ite_eq_right illTyped]

theorem evalCase_single_true (value : V) (other : Option V) :
    B.evalCase choice [(B.trueValue, value)] other = value := by
  have selected := B.evalCase_mem choice (other := other)
    (arms := [(B.trueValue, value)]) (by simp [IsBoolean]) ⟨value, by simp⟩
  simpa using selected

end Silmaril.Logic.Temporal.TLA.DataElab.Booleans
