module

public import Silmaril.SSA.KrishnaswamiAtomicErasure.SC.Thms
public import Silmaril.SSA.KrishnaswamiPoolOrders.Compatibility.Orders.Thms
import Batteries.Tactic.Alias

/-!
# Neel Krishnaswami’s names for SC laws and examples

In *ssa-v2* at `40205948d21147ae5b2b42aff969102051e0c930`, plain pool names
refer to runs. The suffix `S` marks the four-clause order. All proofs and
records are shared with earlier imports. For source paths and hypotheses
see `docs/ssa/ssa-v2/krishnaswami-pool-orders.md`.
-/

@[expose] public section

namespace SSA.PoolOrders

namespace Ref

alias le_newlock_poolS_not_teq := SSA.Designated.Ref.le_newlock_pool_not_teq
alias le_newlock_pool_not_teq := SSA.Designated.Ref.le_newlock_poolR_not_teq
alias not_keepsEffAt_pool := SSA.Designated.Ref.not_keepsEffAt_poolR
alias not_keepsEffAt_poolS := SSA.Designated.Ref.not_keepsEffAt_pool
alias not_keepsEffAt_poolS_acquire := SSA.Designated.Ref.not_keepsEffAt_pool_acquire
alias not_keepsEffAt_poolS_of := SSA.Designated.Ref.not_keepsEffAt_pool_of
alias not_keepsEffAt_pool_acquire := SSA.Designated.Ref.not_keepsEffAt_poolR_acquire
alias not_keepsEffAt_pool_of := SSA.Designated.Ref.not_keepsEffAt_poolR_of
alias not_keepsEff_pool := SSA.Designated.Ref.not_keepsEff_poolR
alias not_keepsEff_poolS := SSA.Designated.Ref.not_keepsEff_pool
alias poolLeAtS_acquire_release := SSA.Designated.Ref.poolLeAt_acquire_release
alias poolLeAtS_newlock_choice := SSA.Designated.Ref.poolLeAt_newlock_choice
alias poolLeAt_newlock_choice := SSA.Designated.Ref.poolLeAtR_newlock_choice

end Ref

namespace Ref.CLaw

alias unit_iff := SSA.RunOrder.Ref.CLaw.unit_iffR
alias unit_iffS := SSA.RunOrder.Ref.CLaw.unit_iff

end Ref.CLaw

namespace SC.CEqReg

alias unit_iff := SSA.Designated.SC.CEqReg.unit_iffR
alias unit_iffS := SSA.Designated.SC.CEqReg.unit_iff
alias validRuns_ofPoolS := SSA.Designated.SC.CEqReg.validRuns_ofPool
alias validRuns_ofPoolS_symm := SSA.Designated.SC.CEqReg.validRuns_ofPool_symm

end SC.CEqReg

namespace SC.PoolEqAtS

alias unit_iff := SSA.Designated.SC.PoolEqAt.unit_iff

end SC.PoolEqAtS

namespace SC.Std

export SSA.RunOrder.SC.Std (ceqReg_poolEq_iff_le ceqReg_poolEq_le_iff n1_le n1_not_leR)

end SC.Std

namespace SC.Std.CLe

alias poolLeAtS_std := SSA.RunOrder.SC.Std.CLe.poolLeAt_std
alias poolLeAtS_std_inner := SSA.RunOrder.SC.Std.CLe.poolLeAt_std_inner
alias poolLeAt_std := SSA.RunOrder.SC.Std.CLe.poolLeAtR_std
alias poolLeAt_std_inner := SSA.RunOrder.SC.Std.CLe.poolLeAtR_std_inner

end SC.Std.CLe

end SSA.PoolOrders
