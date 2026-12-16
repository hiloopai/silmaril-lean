module

public import Silmaril.SSA.KrishnaswamiValidity.Std.LeTEq.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.LeTEq.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Std.Le.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Std.LePool.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/LeTEq.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open _root_.SSA.Designated.SC

open Nom SepAlg Ref

open scoped Pointwise ProdAlg

namespace SC.Std

open _root_.SSA.Std

noncomputable section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- **Refinement, in equality at a type of the standard model, is refinement of the first
segment.** -/
theorem ceqReg_teqEq_le_iff {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy}
    {L : LTyR (thr 𝔸).parts Γ k} {r r' : CTm (thr 𝔸) Γ ξ k .reg} {P : CAssn (thr 𝔸) Γ} :
    CEqReg (teqEq 𝔸) L (CTm.choice r r') r' P ↔
      CValidReg L r P ∧ CValidReg L r' P ∧ SegLeAt L r r' P :=
  ceqReg_ofTEq_le_iff equivariantD16 noInventD16 Heap.w1

/-! ## The example -/

/-- The formula of the lock: `emp`, with the level `0`. -/
def lockE : FmlIn (thr 𝔸) [] := (BodyIn.emp).fml 0

/-- Over `ℓ`: `exit (ιl ())`. -/
def exitL : CTm (thr 𝔸) [Ty.base SBase.lck] (Comp.all9BA _) (.arr (.sum .unit .unit)) .reg :=
  .app .stoup (.inl .unit)

/-- Over `ℓ`: `exit (ιr ())`. -/
def exitR : CTm (thr 𝔸) [Ty.base SBase.lck] (Comp.all9BA _) (.arr (.sum .unit .unit)) .reg :=
  .app .stoup (.inr .unit)

/-- `let ℓ = newlock[emp]; exit (ιl ())`. -/
def lockL : CTm (thr 𝔸) [] .nil (.arr (.sum .unit .unit)) .reg :=
  .newlock lockE exitL

/-- `let ℓ = newlock[emp]; (exit (ιl ()) ⊕ exit (ιr ()))`. -/
def lockLR : CTm (thr 𝔸) [] .nil (.arr (.sum .unit .unit)) .reg :=
  .newlock lockE (CTm.choice exitL exitR)

/-- The type of the exit: `⊤` at each value. -/
def ltyTop : LTyR (thr 𝔸).parts [] (.arr (.sum .unit .unit)) :=
  LTyR.arr (I := (thr 𝔸).parts) (.sum .unit .unit) Assn.top Fx.one

/-- `exit (ιl ())`, from any precondition: the type of the exit is `⊤`. -/
theorem exitL_der (P : CAssn (thr 𝔸) [Ty.base SBase.lck]) :
    CDerOn (specs 𝔸) (eff 𝔸) (ax 𝔸) (fun _ => CRuleD16.NoDet)
      (.reg .part (ltyTop (𝔸 := 𝔸)).wk exitL P Fx.one) := by
  unfold ltyTop exitL
  exact CDerOn.exit (fun _ h => h) .part _ (Fx.le_refl _) fun _ _ _ => trivial

/-- `exit (ιr ())`, from any precondition. -/
theorem exitR_der (P : CAssn (thr 𝔸) [Ty.base SBase.lck]) :
    CDerOn (specs 𝔸) (eff 𝔸) (ax 𝔸) (fun _ => CRuleD16.NoDet)
      (.reg .part (ltyTop (𝔸 := 𝔸)).wk exitR P Fx.one) := by
  unfold ltyTop exitR
  exact CDerOn.exit (fun _ h => h) .part _ (Fx.le_refl _) fun _ _ _ => trivial

/-- The trees of the two exits: they return the two values. -/
theorem den_exitL (γ : (model 𝔸).env [Ty.base SBase.lck]) :
    (exitL (𝔸 := 𝔸)).den γ = Tree.ret (Sum.inl PUnit.unit) := by
  simp only [exitL, Ref.CTm.den, Interpretation.val_lg, Interpretation.val]

theorem den_exitR (γ : (model 𝔸).env [Ty.base SBase.lck]) :
    (exitR (𝔸 := 𝔸)).den γ = Tree.ret (Sum.inr PUnit.unit) := by
  simp only [exitR, Ref.CTm.den, Interpretation.val_lg, Interpretation.val]

end

end SC.Std

end SSA.Designated
