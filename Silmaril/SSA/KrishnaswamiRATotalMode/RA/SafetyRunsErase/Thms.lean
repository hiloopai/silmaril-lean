module

public import Silmaril.SSA.KrishnaswamiSoundIn.RA.SafetyRunsErase.Thms
import Batteries.Tactic.Alias

/-!
# The level reading of release–acquire soundness

[**Neel Krishnaswami**](../../../../../NOTICES/KrishnaswamiSSA/README.md),
*ssa-v2*, `lean/SSA/RA/SafetyRunsErase.lean` at
`1fa142a65bbc71a2af6027c6ee2c1b26ea4eb172`.
Decision 76 keeps these relations and proofs. See the
[guide](../../../../../docs/ssa/ssa-v2/krishnaswami-ra-total-mode.md).
-/

public section
namespace SSA.TotalMode

namespace Ref

export V63e9a0d7.Ref (raRuns raSectRuns raRuns_validAt_iff raPart_validAt_runs raRuns_sub_leRet
  raRunsSafetyPart raRunsSafety raRuns_validReg_sc raRuns_validLab_sc raRuns_roInvAtR raTot_roInvAtR)
export Vff77e904.Ref (raRunsSafety_safeIn_iff raRunsSafety_toRuns)

namespace CJudg
export Vff77e904.Ref.CJudg (semIn_raRuns)
end CJudg

/-- Level soundness uses the revised induction and the level premises of laws and determinism. -/
alias CDerOn.sound_ra_lvl := V8360033b.Ref.CDerOn.sound_ra

end Ref

namespace RAV

/-- Level soundness for a chosen effect algebra, axioms and equations on the standard heap. -/
alias sound_ra_std_ofLaws_lvl := Va743ddf4.RAV.sound_ra_std_ofLaws

/-- The standard level reading requires full uniformity only where enabled. -/
alias sound_ra_std_lvl := Va743ddf4.RAV.sound_ra_std

end RAV
end SSA.TotalMode
