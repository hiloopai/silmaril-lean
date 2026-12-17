module

public import Silmaril.SSA.KrishnaswamiStageOps.Std.LeTEq.Thms
public import Silmaril.SSA.KrishnaswamiPoolLawsR.Conc.LeTEqR.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.Std.Le.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.Std.LePool.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRunOrder.Std.LeTEq

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/LeTEq.lean
   Revision aec6fb553e800aebde68380dab7b86ef6da49fba. See docs/ssa/ssa-v2/krishnaswami-run-order.md. -/

@[expose] public section

namespace SSA.RunOrder

open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Designated.SC

open Nom SepAlg _root_.SSA.RunOrder.Ref

open scoped Pointwise ProdAlg

namespace SC.Std

open _root_.SSA.Std (SBase)
open _root_.SSA.Designated.SC.Std

noncomputable section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- `exit (ιl ())`, from any precondition: the type of the exit is `⊤`. -/
theorem exitL_der (P : CAssn (thr 𝔸) [Ty.base SBase.lck]) :
    CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) (fun _ => CRuleD16.NoDet)
      (.reg .part (ltyTop (𝔸 := 𝔸)).wk exitL P Fx.one) := by
  unfold ltyTop exitL
  exact CDerOn.exit (fun _ h => h) .part _ (Fx.le_refl _) fun _ _ _ => trivial

/-- `exit (ιr ())`, from any precondition. -/
theorem exitR_der (P : CAssn (thr 𝔸) [Ty.base SBase.lck]) :
    CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) (fun _ => CRuleD16.NoDet)
      (.reg .part (ltyTop (𝔸 := 𝔸)).wk exitR P Fx.one) := by
  unfold ltyTop exitR
  exact CDerOn.exit (fun _ h => h) .part _ (Fx.le_refl _) fun _ _ _ => trivial

/-- The two readings of `lockL ≤ lockLR`. -/
theorem lockL_le_pool_not_teq :
    CEqReg (poolEq 𝔸) ltyTop (CTm.choice lockL lockLR) lockLR Assn.top ∧
      ¬ CEqReg (teqEq 𝔸) ltyTop (CTm.choice lockL lockLR) lockLR Assn.top :=
  proof_lockL_le_pool_not_teq

/-- **`lockL ≤ lockLR` holds of the equality of pools.** -/
theorem lockL_le_pool :
    CEqReg (poolEq 𝔸) ltyTop (CTm.choice lockL lockLR) lockLR Assn.top :=
  lockL_le_pool_not_teq.1

end

end SC.Std

end SSA.RunOrder
