module

public import Silmaril.SSA.KrishnaswamiTotalRuns.Run.SysSteps.Thms
public import Silmaril.SSA.TotalRuns.Steps.Defs
import Silmaril.Proofs.SSA.KrishnaswamiTotalRuns.Compatibility.Steps

/-! # Comparing the two tests for infinitely many steps

Silmaril's comparison with Neel Krishnaswami's *ssa-v2*,
`notes/concurrent/total-runs.md` §9. See `NOTICES/KrishnaswamiSSA`.
-/

public section
namespace SSA.TotalRuns

variable {Y : Type*} (S : Sys Y) (s : Y)

/-- Bottom can satisfy the author's test even when the system takes no internal step. -/
theorem stepsInf_iff : S.StepsInf s ↔ (∃ t, S.Reach s t ∧ S.bot t) ∨ InfSteps S s :=
  Proofs.stepsInf_iff S s

/-- The two formulations of P2 agree at every state of every system. -/
theorem finiteSteps_iff : FiniteSteps S s ↔ ¬ S.StepsInf s := by
  simp only [stepsInf_iff, FiniteSteps, not_or, not_exists, not_and]

end SSA.TotalRuns
