module

public import Silmaril.Logic.Milawa.Level11.Rewrite.Forced.Defs
import Silmaril.Proofs.Logic.Milawa.Level11.Forced

public section

namespace Silmaril.Milawa.Level11.Rewrite

/-- The exact ordered checked child clauses suffice in the formula compiler's
context. The empty vector has no formula compiler obligations. -/
theorem lowerForcedList_complete {ctx : Context} {formulas : List Formula}
    (input : GoalVector ctx (forcedClauses formulas))
    (env : formulas = [] ∨ Bridge.formulaEnvOk ctx = true) :
    ∃ output : FormulaVector ctx formulas,
      ForcedBridge.general.lowerVector formulas input = some output :=
  Proofs.lowerForcedList_complete input env

end Silmaril.Milawa.Level11.Rewrite
