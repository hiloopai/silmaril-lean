module

public import Silmaril.SSA.KrishnaswamiClosedRuns.Conc.EqPoolHolesRuns.Thms
public import Silmaril.SSA.KrishnaswamiPoolOrders.Compatibility.Orders.Thms
public import Silmaril.SSA.KrishnaswamiSwitch.Conc.Defs
import Batteries.Tactic.Alias

/-!
# Soundness and contextual equality at the switch

Neel Krishnaswami, *ssa-v2*, revision `945d621412185caf8742b5dff0f7ac512a6180b3`.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/ssa-v2/krishnaswami-switch.md`.

Each statement keeps its model hypotheses and the restrictions on enabled rules.
-/

public section

namespace SSA.V945d6214

/-! ## Effects on the run order -/

alias Ref.CDerOn.ctxEq := SSA.V4b3f8f5b.Ref.CDerOn.ctxEqR_order
alias Ref.CDerOn.eqReg_pool := SSA.V4b3f8f5b.Ref.CDerOn.eqReg_pool_order
alias Ref.CDerOn.lab_valid := SSA.V4b3f8f5b.Ref.CDerOn.lab_order
alias Ref.CDerOn.regT_valid := SSA.V4b3f8f5b.Ref.CDerOn.regT_order
alias Ref.CDerOn.reg_valid := SSA.V4b3f8f5b.Ref.CDerOn.reg_order
alias Ref.CDerOn.sem_pool := SSA.V4b3f8f5b.Ref.CDerOn.sem_pool_order
alias Ref.CDerOn.sound := SSA.V4b3f8f5b.Ref.CDerOn.soundOrder
alias Ref.CDerOn.soundIn := SSA.V4b3f8f5b.Ref.CDerOn.soundInOrder
alias Ref.CJudg.Sem.valid := SSA.V4b3f8f5b.Ref.CJudg.SemOrder.validOrder
alias Ref.CJudg.SemIn.tySafe := SSA.V4b3f8f5b.Ref.CJudg.SemInOrder.tySafe
alias Ref.CJudg.SemIn.valid := SSA.V4b3f8f5b.Ref.CJudg.SemInOrder.validOrder
alias Ref.CJudg.semIn_scRuns := SSA.V4b3f8f5b.Ref.CJudg.semInOrder_scRuns

/-! ## Threadwise safety and segment effects -/

alias Ref.CDer.sound_inner_seg := SSA.RunOrder.Ref.CDer.sound_inner
alias Ref.CDer.sound_seg := SSA.RunOrder.Ref.CDer.sound
alias Ref.CDer.valid_seg := SSA.RunOrder.Ref.CDer.valid
alias Ref.CDerOn.ctxEqR_inner_seg := SSA.RunOrder.Ref.CDerOn.ctxEqR_inner
alias Ref.CDerOn.ctxEqR_thr_seg := SSA.RunOrder.Ref.CDerOn.ctxEqR_thr
alias Ref.CDerOn.ctxEq_thr_seg := SSA.PoolOrders.Ref.CDerOn.ctxEq_thr
alias Ref.CDerOn.eq_sound_pool_thr_seg := SSA.PoolOrders.Ref.CDerOn.eq_sound_pool_thr
alias Ref.CDerOn.poolEqAt_thr_seg := SSA.PoolOrders.Ref.CDerOn.poolEqAt_thr
alias Ref.CDerOn.sem_pool_seg := SSA.PoolOrders.Ref.CDerOn.sem_pool
alias Ref.CDerOn.soundIn_seg := SSA.RunOrder.Ref.CDerOn.soundIn
alias Ref.CDerOn.sound_seg := SSA.RunOrder.Ref.CDerOn.sound
alias Ref.CDerOn.valid_of_seg := SSA.RunOrder.Ref.CDerOn.valid_of
alias Ref.CDerOn.valid_seg := SSA.RunOrder.Ref.CDerOn.valid
alias Ref.CJudg.SafeByThread.safe := SSA.Ref.CJudg.Safe.safeRuns
alias Ref.CJudg.SemInSeg.tySafe := SSA.Lockset.Ref.CJudg.SemIn.tySafe
alias Ref.CJudg.SemInSeg.valid := SSA.Specified.Ref.CJudg.SemIn.valid
alias Ref.CJudg.SemSeg.valid := SSA.Designated.Ref.CJudg.Sem.valid
alias Ref.CJudg.semInSeg_sc := SSA.Specified.Ref.CJudg.semIn_sc

/-! ## Run validity and segment effects -/

alias Ref.CDerOn.eqReg_pool_runsSeg := SSA.RunOrder.Ref.CDerOn.eqReg_pool_runs
alias Ref.CDerOn.leRet_eqLab_runsSeg := SSA.RunOrder.Ref.CDerOn.leRet_eqLab_runs
alias Ref.CDerOn.leRet_eqReg_runsSeg := SSA.RunOrder.Ref.CDerOn.leRet_eqReg_runs
alias Ref.CDerOn.sem_pool_runsSeg := SSA.RunOrder.Ref.CDerOn.sem_pool_runs
alias Ref.CDerOn.soundIn_runsSeg := SSA.RunOrder.Ref.CDerOn.soundInRuns
alias Ref.CDerOn.sound_runsSeg := SSA.RunOrder.Ref.CDerOn.soundOnRuns
alias Ref.CDerOn.valid_runsSeg := SSA.RunOrder.Ref.CDerOn.validOnRuns
alias Ref.CJudg.SemInRunsSeg.tySafe := SSA.Designated.Ref.CJudg.SemInRuns.tySafe
alias Ref.CJudg.SemInRunsSeg.validRunsSeg := SSA.Designated.Ref.CJudg.SemInRuns.validRuns
alias Ref.CJudg.SemRunsSeg.validRunsSeg := SSA.Designated.Ref.CJudg.SemRuns.validRuns
alias Ref.CJudg.ValidSeg.validRunsSeg := SSA.Ref.CJudg.Valid.validRuns
alias Ref.CJudg.semInRunsSeg_scRuns := SSA.Designated.Ref.CJudg.semInRuns_scRuns

end SSA.V945d6214
