module

public import Silmaril.SSA.KrishnaswamiDesignations.Std.LeTEq.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Std.ModelBlock.Thms
public import Silmaril.SSA.KrishnaswamiPoolLawsR.Conc.LeTEqR.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.Std.EqPool.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Conc.AssnLaws.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Conc.EqTEqSound.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Std.Eff.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Std.Le.Thms
import Silmaril.Proofs.SSA.KrishnaswamiStep2.Std.LeTEq

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/LeTEq.lean
   Revision ff77e9047eafd3ef8dc127ac841d28152639861d. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.Vff77e904

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated.SC
open _root_.SSA.Vff77e904.Ref
open _root_.SSA.Designated.SC.Std
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace SC.Std

noncomputable section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

local macro "ok" : term => `(by decide)

/-- `exit (ιl ())`, from any precondition: the type of the exit is `⊤`. -/
theorem exitL_der (P : CAssn (thr 𝔸) [Ty.base SSA.Std.SBase.lck]) :
    CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) (fun _ => Ref.CRule.NoDetA1)
      (.reg .part (ltyTop (𝔸 := 𝔸)).wk exitL P Fx.one) :=
  proof_exitL_der P

/-- `exit (ιr ())`, from any precondition. -/
theorem exitR_der (P : CAssn (thr 𝔸) [Ty.base SSA.Std.SBase.lck]) :
    CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) (fun _ => Ref.CRule.NoDetA1)
      (.reg .part (ltyTop (𝔸 := 𝔸)).wk exitR P Fx.one) :=
  proof_exitR_der P

/-- `lockL` is valid from `⊤`. -/
theorem lockL_valid : CValidReg ltyTop (lockL (𝔸 := 𝔸)) Assn.top :=
  proof_lockL_valid

/-- `lockLR` is valid from `⊤`. -/
theorem lockLR_valid : CValidReg ltyTop (lockLR (𝔸 := 𝔸)) Assn.top :=
  proof_lockLR_valid

/-- **The continuations are in `≤`**, in equality at a type, at any precondition:
`exit (ιl ()) ≤ exit (ιl ()) ⊕ exit (ιr ())`. -/
theorem exitL_le_teq (P : CAssn (thr 𝔸) [Ty.base SSA.Std.SBase.lck]) :
    TEqAt (ltyTop (𝔸 := 𝔸)).wk (CTm.choice exitL (CTm.choice exitL exitR))
      (CTm.choice exitL exitR) P :=
  proof_exitL_le_teq P

/-- The two readings of `lockL ≤ lockLR`. -/
theorem lockL_le_pool_not_teq :
    CEqReg (RunOrder.SC.Std.poolEq 𝔸) ltyTop (CTm.choice lockL lockLR) lockLR Assn.top ∧
      ¬ CEqReg (teqEq 𝔸) ltyTop (CTm.choice lockL lockLR) lockLR Assn.top :=
  proof_lockL_le_pool_not_teq

/-- **`lockL ≤ lockLR` holds of the equality of pools.** -/
theorem lockL_le_pool :
    CEqReg (RunOrder.SC.Std.poolEq 𝔸) ltyTop (CTm.choice lockL lockLR) lockLR Assn.top :=
  lockL_le_pool_not_teq.1

/-- **`lockL ≤ lockLR` does not hold of equality at a type.** -/
theorem lockL_not_le_teq :
    ¬ CEqReg (teqEq 𝔸) ltyTop (CTm.choice lockL lockLR) lockLR Assn.top :=
  lockL_le_pool_not_teq.2

end

end SC.Std

end SSA.Vff77e904
