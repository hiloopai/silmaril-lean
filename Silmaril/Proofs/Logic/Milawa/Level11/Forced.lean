module

public import Silmaril.Logic.Milawa.Level11.Rewrite.Forced.Defs

public section

namespace Silmaril.Milawa.Level11.Rewrite.Proofs

theorem lowerForcedList_complete {ctx : Context} {formulas : List Formula}
    (input : GoalVector ctx (forcedClauses formulas))
    (env : formulas = [] ∨ Bridge.formulaEnvOk ctx = true) :
    ∃ output : FormulaVector ctx formulas,
      ForcedBridge.general.lowerVector formulas input = some output := by
  rcases GoalVector.check_complete input.matchesGoals_eq input.checked with ⟨v, checked, _⟩
  cases formulas with
  | nil =>
    rw [show ForcedBridge.general.lowerVector [] input =
      FormulaVector.check ctx [] [] by simp [ForcedBridge.lowerVector, ForcedBridge.general,
        lowerForcedList, checked]]
    exact ⟨⟨[], rfl, rfl⟩, rfl⟩
  | cons f fs =>
    have ok : Bridge.formulaEnvOk ctx = true := env.resolve_left (List.cons_ne_nil _ _)
    let out := proveForcedList (Bridge.formulaEnv_of_ok ok) (f :: fs) v
    refine ⟨out, ?_⟩
    simp [ForcedBridge.lowerVector, ForcedBridge.general, lowerForcedList, checked, ok,
      FormulaVector.check, out.claims, out.checked, out]


end Silmaril.Milawa.Level11.Rewrite.Proofs
