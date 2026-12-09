module

public import Silmaril.Logic.Milawa.Level11.Use.Defs

public section

namespace Silmaril.Milawa.Level11.Proofs

theorem compileUse_complete {ctx : Context} {extra : Level1.Appeal} {old new : Goals}
    (oldOk : goalsOk ctx old = true) (source : useSourceOk ctx extra old new = true)
    (env : Bridge.useEnvOk ctx = true) (input : GoalVector ctx new) :
    ∃ output : GoalVector ctx old, compileUse ctx extra old input.proofs = some output.proofs := by
  simp only [useSourceOk, Bool.and_eq_true_iff, beq_iff_eq] at source
  cases old with
  | nil => simp [useGoals] at source
  | cons first rest =>
    cases first with
    | nil => simp [goalsOk] at oldOk
    | cons head tail =>
      have goalEq := Option.some.inj source.1
      subst new
      let valid : CheckedAppeal ctx extra.claim := ⟨extra, rfl, source.2⟩
      refine ⟨useBackward (Bridge.useEnv_of_ok env) valid head tail rest input, ?_⟩
      simp [compileUse, env, CheckedAppeal.ofCheck, source.2, GoalVector.check,
        input.matchesGoals_eq, input.checked, valid]

end Silmaril.Milawa.Level11.Proofs
