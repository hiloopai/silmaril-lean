module

public import Silmaril.Logic.Milawa.Level11.Use.Defs
import Silmaril.Proofs.Logic.Milawa.Level11.Use

public section

namespace Silmaril.Milawa.Level11

/-- The USE guard and ambient source entries suffice to produce a checked
backward vector from checked current children. -/
theorem compileUse_complete {ctx : Context} {extra : Level1.Appeal} {old new : Goals}
    (oldOk : goalsOk ctx old = true) (source : useSourceOk ctx extra old new = true)
    (env : Bridge.useEnvOk ctx = true) (input : GoalVector ctx new) :
    ∃ output : GoalVector ctx old, compileUse ctx extra old input.proofs = some output.proofs :=
  Proofs.compileUse_complete oldOk source env input

end Silmaril.Milawa.Level11
