module

public import Silmaril.SSA.KrishnaswamiEqEffect.SC.Std.LePool.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Std.LeTEq.Thms
import Silmaril.Proofs.SSA.KrishnaswamiEqEffect.SC.Std.LeTEq

/-!
Neel Krishnaswami, *ssa-v2*, `lean/SSA/SC/Std/LeTEq.lean`
at `a743ddf418004dd17b504a146be59e99a84b64d5`. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.Va743ddf4

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated.SC
open _root_.SSA.Va743ddf4.Ref
open _root_.SSA.Designated.SC.Std
open _root_.SSA.Vff77e904.SC.Std
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace SC.Std

noncomputable section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

local macro "ok" : term => `(by decide)

theorem exitL_der (P : CAssn (thr 𝔸) [Ty.base SSA.Std.SBase.lck]) :
    CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) (ax 𝔸) (fun _ => Ref.CRuleD16.NoDetA1)
      (.reg .part (ltyTop (𝔸 := 𝔸)).wk exitL P Fx.one) :=
  proof_exitL_der P

theorem exitR_der (P : CAssn (thr 𝔸) [Ty.base SSA.Std.SBase.lck]) :
    CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) (ax 𝔸) (fun _ => Ref.CRuleD16.NoDetA1)
      (.reg .part (ltyTop (𝔸 := 𝔸)).wk exitR P Fx.one) :=
  proof_exitR_der P

theorem lockL_valid : CValidReg ltyTop (lockL (𝔸 := 𝔸)) Assn.top :=
  proof_lockL_valid

theorem lockLR_valid : CValidReg ltyTop (lockLR (𝔸 := 𝔸)) Assn.top :=
  proof_lockLR_valid

theorem exitL_le_teq (P : CAssn (thr 𝔸) [Ty.base SSA.Std.SBase.lck]) :
    TEqAt (ltyTop (𝔸 := 𝔸)).wk (CTm.choice exitL (CTm.choice exitL exitR))
      (CTm.choice exitL exitR) P :=
  proof_exitL_le_teq P

theorem lockL_le_pool_not_teq :
    CEqReg (RunOrder.SC.Std.poolEq 𝔸) ltyTop (CTm.choice lockL lockLR) lockLR Assn.top ∧
      ¬ CEqReg (teqEq 𝔸) ltyTop (CTm.choice lockL lockLR) lockLR Assn.top :=
  proof_lockL_le_pool_not_teq

theorem lockL_le_pool :
    CEqReg (RunOrder.SC.Std.poolEq 𝔸) ltyTop (CTm.choice lockL lockLR) lockLR Assn.top :=
  lockL_le_pool_not_teq.1

theorem lockL_not_le_teq :
    ¬ CEqReg (teqEq 𝔸) ltyTop (CTm.choice lockL lockLR) lockLR Assn.top :=
  lockL_le_pool_not_teq.2

end

end SC.Std

end SSA.Va743ddf4
