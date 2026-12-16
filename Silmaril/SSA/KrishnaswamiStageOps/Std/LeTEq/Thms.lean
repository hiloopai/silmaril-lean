module

public import Silmaril.SSA.KrishnaswamiOpSpecs.Std.LeTEq.Thms
public import Silmaril.SSA.KrishnaswamiStageOps.Std.LePool.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/LeTEq.lean
   Revision e12336bd2bf1086fc0c25a4b0fdf748215ba19a5. See docs/ssa/ssa-v2/krishnaswami-stage-ops.md. -/

@[expose] public section

namespace SSA.Lockset

open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Designated.SC

open Nom SepAlg _root_.SSA.Lockset.Ref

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

end

end SC.Std

end SSA.Lockset
