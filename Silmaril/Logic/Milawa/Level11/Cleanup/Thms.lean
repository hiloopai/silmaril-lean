module

public import Silmaril.Logic.Milawa.Level11.Cleanup.Defs
import Silmaril.Proofs.Logic.Milawa.Level11.Cleanup

public section

namespace Silmaril.Milawa.Level11

/-- The exact cleanup guard and ambient source entries suffice to recover
every old goal from the checked ordered residual vector. -/
theorem compileCleanup_complete {ctx : Context} {old new : Goals}
    (oldOk : goalsOk ctx old = true) (newOk : goalsOk ctx new = true)
    (source : cleanupSourceOk old new = true) (env : Bridge.cleanupEnvOk ctx = true)
    (input : GoalVector ctx new) :
    ∃ output : GoalVector ctx old, compileCleanup ctx old new input.proofs = some output.proofs :=
  Proofs.compileCleanup_complete oldOk newOk source env input

end Silmaril.Milawa.Level11
