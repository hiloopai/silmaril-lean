module

public import Silmaril.SSA.KrishnaswamiDetThruAll.Std.DetConv.Thms
public import Silmaril.SSA.KrishnaswamiSharedContexts.Std.EqPoolHolesRuns.Thms
public import Silmaril.SSA.KrishnaswamiSwitch.Conc.Thms
import Batteries.Tactic.Alias

/-!
# Standard SC soundness and examples

Neel Krishnaswami, *ssa-v2*, revision `945d621412185caf8742b5dff0f7ac512a6180b3`.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/ssa-v2/krishnaswami-switch.md`.

The plain equation theorem checks unrestricted uniformity and total invariance
where enabled. The special case for program 3 needs neither hypothesis.
-/

public section

namespace SSA.V945d6214

/-! ## Effects on the run order -/

alias SC.Std.CDerOn.reg_std_ofDet := SSA.V4b3f8f5b.SC.Std.CDerOn.reg_order_std_laws
alias SC.Std.CDerOn.reg_std_ofLaws := SSA.V4b3f8f5b.SC.Std.CDerOn.reg_order_std
alias SC.Std.CDerOn.sound_std := SSA.Vb0560279.SC.Std.CDerOn.soundOrder_std_det
alias SC.Std.CDerOn.sound_std_ofConv := SSA.V4b3f8f5b.SC.Std.CDerOn.soundOrder_std_laws_ofConv
alias SC.Std.CDerOn.sound_std_ofDet := SSA.V4b3f8f5b.SC.Std.CDerOn.soundOrder_std_laws
alias SC.Std.CDerOn.sound_std_ofLaws := SSA.V4b3f8f5b.SC.Std.CDerOn.soundOrder_std
alias SC.Std.CDerOn.sound_std_ofLaws_ofConv := SSA.V4b3f8f5b.SC.Std.CDerOn.soundOrder_std_ofConv
alias SC.Std.CEq.ctxEq_std_ofDet := SSA.V4b3f8f5b.SC.Std.CEq.ctxEqR_std_order_laws
alias SC.Std.CEq.ctxEq_std_ofLaws := SSA.V4b3f8f5b.SC.Std.CEq.ctxEqR_std_order
alias SC.Std.CEq.sound_std := SSA.Vb0560279.SC.Std.CEq.sound_std_order_det
alias SC.Std.CEq.sound_std_ofConv := SSA.V4b3f8f5b.SC.Std.CEq.sound_std_order_laws_ofConv
alias SC.Std.CEq.sound_std_ofDet := SSA.V4b3f8f5b.SC.Std.CEq.sound_std_order_laws
alias SC.Std.CEq.sound_std_ofLaws := SSA.V4b3f8f5b.SC.Std.CEq.sound_std_order
alias SC.Std.prog3_ctxEq := SSA.V014e1d3a.SC.Std.prog3_ctxEqR_order_laws
alias SC.Std.prog3_ctxEq_ofLaws := SSA.V4b3f8f5b.SC.Std.prog3_ctxEqR_order

/-! ## Threadwise safety and segment effects -/

alias SC.Std.CEq.ctxEqR_std_inner_seg := SSA.RunOrder.SC.Std.CEq.ctxEqR_std_inner
alias SC.Std.CEq.ctxEqR_std_seg := SSA.RunOrder.SC.Std.CEq.ctxEqR_std
alias SC.Std.CEq.ctxEq_std_inner_seg := SSA.RunOrder.SC.Std.CEq.ctxEq_std_inner
alias SC.Std.CEq.ctxEq_std_of_thr_seg := SSA.RunOrder.SC.Std.CEq.ctxEq_std_of_thr
alias SC.Std.CEq.ctxEq_std_seg := SSA.RunOrder.SC.Std.CEq.ctxEq_std
alias SC.Std.CEq.out_ctx_std_of_thr_seg := SSA.RunOrder.SC.Std.CEq.out_ctx_std_of_thr
alias SC.Std.CEq.out_ctx_std_seg := SSA.RunOrder.SC.Std.CEq.out_ctx_std
alias SC.Std.CEq.poolEqAtS_std_seg := SSA.PoolOrders.SC.Std.CEq.poolEqAtS_std
alias SC.Std.CEq.poolEqAt_std_seg := SSA.PoolOrders.SC.Std.CEq.poolEqAt_std
alias SC.Std.CEq.sound_std_seg := SSA.RunOrder.SC.Std.CEq.sound_std
alias SC.Std.prog3_ctxEqR_seg := SSA.Designated.SC.Std.prog3_ctxEqR
alias SC.Std.prog3_ctxEq_seg := SSA.Designated.SC.Std.prog3_ctxEq
alias SC.Std.prog3_exits_ctx_seg := SSA.Designated.SC.Std.prog3_exits_ctx
alias SC.Std.prog3_out_ctx_seg := SSA.Designated.SC.Std.prog3_out_ctx

end SSA.V945d6214
