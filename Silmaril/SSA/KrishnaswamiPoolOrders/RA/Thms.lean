module

public import Silmaril.SSA.KrishnaswamiAtomicErasure.RA.Thms
public import Silmaril.SSA.KrishnaswamiPoolOrders.Compatibility.Orders.Thms
import Batteries.Tactic.Alias

/-!
# Neel Krishnaswami’s names for release/acquire adequacy

In *ssa-v2* at `40205948d21147ae5b2b42aff969102051e0c930`, plain pool names
refer to runs. The suffix `S` marks the four-clause order. All proofs and
records are shared with earlier imports. For source paths and hypotheses
see `docs/ssa/ssa-v2/krishnaswami-pool-orders.md`.
-/

@[expose] public section

namespace SSA.PoolOrders

namespace Ref

noncomputable abbrev eqPool := @SSA.Designated.Ref.eqPoolR
noncomputable abbrev eqPoolS := @SSA.Designated.Ref.eqPool
alias sat_eqPoolS_ra := SSA.RunOrder.Ref.sat_eqPool_ra
alias sat_eqPool_ra := SSA.RunOrder.Ref.sat_eqPoolR_ra

end Ref

namespace Ref.CDerOn

alias ctxEq_thr_ra := SSA.RunOrder.Ref.CDerOn.ctxEq_thr_raR
alias ctxEq_thr_raS := SSA.RunOrder.Ref.CDerOn.ctxEq_thr_ra
alias ctxEq_thr_ra_of_sat := SSA.RunOrder.Ref.CDerOn.ctxEq_thr_raR_of_sat

end Ref.CDerOn

namespace SC.CEqReg

alias ctxEq_ra := SSA.Designated.SC.CEqReg.ctxEq_raR
alias ctxEq_raS := SSA.Designated.SC.CEqReg.ctxEq_ra

end SC.CEqReg

namespace SC.PoolEqAtS

alias ctxEq_ra := SSA.Designated.SC.PoolEqAt.ctxEq_ra

end SC.PoolEqAtS

end SSA.PoolOrders
