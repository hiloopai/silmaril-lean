module

public import Silmaril.SSA.KrishnaswamiStartedRA.AdequacyRuns.Thms

/-!
# Guarded RA soundness and closed total adequacy

[**Neel Krishnaswami**](../../../NOTICES/KrishnaswamiSSA/README.md),
*ssa-v2* at `933cfb5aff9ca6264a259df42209cfcd84a2c1f3`.
Select `SSA.V933cfb5a` for this reading. The exports below keep the earlier
partial and level statements. See the [guide](../../../docs/ssa/ssa-v2/krishnaswami-started-ra.md).
-/

public section

namespace SSA.V933cfb5a

namespace Ref
export V63e9a0d7.Ref (raRuns raSectRuns raRuns_validAt_iff raPart_validAt_runs raRuns_sub_leRet
  raRunsSafetyPart raRunsSafety raRuns_validReg_sc raRuns_validLab_sc raRuns_roInvAtR raTot_roInvAtR)
export Vff77e904.Ref (raRunsSafety_safeIn_iff raRunsSafety_toRuns)
export Vccc6d3b1.Ref (scRuns_validRuns_exit scRuns_run_triple_ra raRuns_run_triple_ra scRuns_exits_frame_ra)

namespace CJudg
export Vff77e904.Ref.CJudg (semIn_raRuns)
end CJudg

namespace CDerOn
export TotalMode.Ref.CDerOn (sound_ra_lvl)
export Va743ddf4.Ref.CDerOn (run_triple_ra)
end CDerOn
end Ref

namespace RAV
export TotalMode.RAV (sound_ra_std_ofLaws_lvl sound_ra_std_lvl)
export Va743ddf4.RAV (run_triple_std_ofLaws run_triple_std)
export V48b69ab8.RAV (run_triple_std_noUnif)
end RAV

end SSA.V933cfb5a
