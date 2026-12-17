module

public import Silmaril.SSA.KrishnaswamiJudgRuns.Conc.JudgSemRuns.Thms
public import Silmaril.SSA.KrishnaswamiJudgRuns.Conc.EqCongRuns.Thms
public import Silmaril.SSA.KrishnaswamiJudgRuns.Conc.EqEffRuns.Thms
public import Silmaril.SSA.KrishnaswamiJudgRuns.Conc.EqLawSatRuns.Thms
public import Silmaril.SSA.KrishnaswamiJudgRuns.Conc.EqSafeRuns.Thms

/-!
# Neel Krishnaswami’s SC judgments on valid runs

The five additions at ssa-v2 revision 49fd2e6a887431e970d0ac7d1bf321a7ff42da72.
The effect clause still uses segments. The instance `EqSemRuns.ofValid` relates
any two trees valid at the same part. See
`docs/ssa/ssa-v2/comparisons/krishnaswami-judg-runs.md`.
-/
