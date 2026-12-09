module

public import Silmaril.Logic.Milawa.Level11.Cleanup.Defs

public section

namespace Silmaril.Milawa.Level11.Proofs

theorem compileCleanup_complete {ctx : Context} {old new : Goals}
    (oldOk : goalsOk ctx old = true) (newOk : goalsOk ctx new = true)
    (source : cleanupSourceOk old new = true) (env : Bridge.cleanupEnvOk ctx = true)
    (input : GoalVector ctx new) :
    ∃ output : GoalVector ctx old, compileCleanup ctx old new input.proofs = some output.proofs := by
  have result : cleanupGoals old = some new :=
    beq_iff_eq.mp (Bool.and_eq_true_iff.mp source).2
  refine ⟨cleanupBackward (Bridge.cleanupEnv_of_ok env) new newOk input old oldOk
    (cleanup_cover result), ?_⟩
  simp [compileCleanup, env, oldOk, newOk, result, GoalVector.check,
    input.matchesGoals_eq, input.checked]

end Silmaril.Milawa.Level11.Proofs
