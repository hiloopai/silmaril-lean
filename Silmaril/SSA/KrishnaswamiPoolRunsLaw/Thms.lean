module

public import Silmaril.SSA.KrishnaswamiPoolRunsLaw.Conc.EqPoolRunsLaw.Thms
public import Silmaril.SSA.KrishnaswamiPoolRunsLaw.Std.SoundRunsOrder.Thms
public import Silmaril.SSA.KrishnaswamiPoolRunsLaw.Historical.Discard.Thms
public import Silmaril.SSA.KrishnaswamiPoolRunsLaw.Historical.Standard.Thms

/-!
# Neel Krishnaswami’s SC pool laws on runs

The corrected discard premise at `09a15d4c` asks for refinement to a return.
The earlier premise at `3e4adae` is isolated under `SSA.V3e4adae`.
See `docs/ssa/ssa-v2/comparisons/krishnaswami-pool-runs-law.md`.
-/

public section

-- The other source declarations are shared between the two revisions.
namespace SSA.V3e4adae.Ref
export _root_.SSA.Ref (PoolEqTRuns PoolThreadLawsRuns PoolForkLawsRuns PoolRoLawsOrder
  PoolInnerLawsRuns poolEqAtRuns_of ceqRegRuns_pool_iff satOrder_pool_iff
  poolLawRuns_newlockDestroy poolLawRuns_acquireRelease poolLawRuns_joinJoin
  poolLawRuns_detachJoin poolLawRuns_detachDetach poolLawRuns_detachNewlock
  poolLawRuns_detachAcquire poolLawRuns_detachRelease poolLawRuns_detachDestroy
  poolLawRuns_detachFork poolLawRuns_forkFork poolThreadLawsRuns agreeAtAll_observe
  poolEqAtRuns_observe poolInnerLawsRuns poolEqAtRuns_ofLaws satOrder_ofPool)
end SSA.V3e4adae.Ref

namespace SSA.V3e4adae.SC
export _root_.SSA.SC (PoolEqAtRuns AgreeAtAll)
namespace AgreeAtAll
export _root_.SSA.SC.AgreeAtAll (agreeAt poolEqAtRuns)
end AgreeAtAll
namespace Std
export _root_.SSA.SC.Std (satOrder_std)
export _root_.SSA.Designated.SC.Std (poolEqRuns)
namespace CDerOn
export _root_.SSA.Designated.SC.Std.CDerOn (soundOrder_std reg_order_std)
end CDerOn
namespace CEq
export _root_.SSA.Designated.SC.Std.CEq (sound_std_order)
end CEq
end Std
end SSA.V3e4adae.SC
