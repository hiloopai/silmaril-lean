module

public import Silmaril.SSA.Krishnaswami9BA.Conc.LeTEq.Thms
public import Silmaril.SSA.Krishnaswami9BA.Std.Le.Thms
public import Silmaril.SSA.Krishnaswami9BA.Std.LePool.Thms
public import Silmaril.SSA.Krishnaswami9BA.Std.EqTEq.Thms
public import Silmaril.SSA.Krishnaswami9BA.Std.Fml.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/LeTEq.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

/-!
# Refinement at the standard model: equality at a type, and a refinement that it does not have
(notes/concurrent/equations.md 4.11, "Refinement", (b))

`Conc/LeTEq.lean` at the standard model, whose equality at a type is `Std.teqEq`, and the example
that tells the two readings of `≤` apart.

* `Std.ceqReg_teqEq_le_iff`: **`r ⊕ r' = r'` holds of equality at a type of the standard model if
  and only if `r` and `r'` are valid and the first segment of `r` is below that of `r'`, with
  ends related by `≈_T`** (`SegLeAt`).
* The example, with the lock formula `emp` and the exit type `⊤`:

      lockL  := let ℓ = newlock[emp]; exit (ιl ())
      lockLR := let ℓ = newlock[emp]; (exit (ιl ()) ⊕ exit (ιr ()))

  `Std.lockL_valid`, `Std.lockLR_valid`: both are valid from `⊤`, by derivations.
  `Std.exitL_le_teq`: the continuations are in `≤`, in equality at a type:
  `exit (ιl ()) ≤ exit (ιl ()) ⊕ exit (ιr ())`.
  `Std.lockL_le_pool`: **`lockL ≤ lockLR` holds of the equality of pools.**
  `Std.lockL_not_le_teq`: **`lockL ≤ lockLR` does not hold of equality at a type.**
  So `≤` read in equality at a type is not kept by `newlock`, and is not an order in which a
  region is below another when each of its steps is matched: the two regions are the same
  thread node, and the continuations are in `≤` and are not equal.
-/

@[expose] public section

namespace SSA

open Nom SepAlg Ref

open scoped Pointwise ProdAlg

namespace Std

noncomputable section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- **Refinement, in equality at a type of the standard model, is refinement of the first
segment.** -/
theorem ceqReg_teqEq_le_iff {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy}
    {L : LTyRD16 (thrD16 𝔸).parts Γ k} {r r' : CTm9BA (thrD16 𝔸) Γ ξ k .reg} {P : CAssnD16 (thrD16 𝔸) Γ} :
    CEqReg9BA (teqEqD16 𝔸) L (CTm9BA.choice r r') r' P ↔
      CValidReg9BA L r P ∧ CValidReg9BA L r' P ∧ SegLeAt L r r' P :=
  ceqReg_ofTEq_le_iff equivariantD16 noInventD16 Heap.w1

/-! ## The example -/

/-- The formula of the lock: `emp`, with the level `0`. -/
def lockE : FmlInD16 (thrD16 𝔸) [] := (BodyInD16.emp).fml 0

/-- Over `ℓ`: `exit (ιl ())`. -/
def exitL : CTm9BA (thrD16 𝔸) [Ty.base SBase.lck] (Comp.all9BA _) (.arr (.sum .unit .unit)) .reg :=
  .app .stoup (.inl .unit)

/-- Over `ℓ`: `exit (ιr ())`. -/
def exitR : CTm9BA (thrD16 𝔸) [Ty.base SBase.lck] (Comp.all9BA _) (.arr (.sum .unit .unit)) .reg :=
  .app .stoup (.inr .unit)

/-- `let ℓ = newlock[emp]; exit (ιl ())`. -/
def lockL : CTm9BA (thrD16 𝔸) [] .nil (.arr (.sum .unit .unit)) .reg :=
  .newlock lockE exitL

/-- `let ℓ = newlock[emp]; (exit (ιl ()) ⊕ exit (ιr ()))`. -/
def lockLR : CTm9BA (thrD16 𝔸) [] .nil (.arr (.sum .unit .unit)) .reg :=
  .newlock lockE (CTm9BA.choice exitL exitR)

/-- The type of the exit: `⊤` at each value. -/
def ltyTop : LTyRD16 (thrD16 𝔸).parts [] (.arr (.sum .unit .unit)) :=
  LTyRD16.arr (I := (thrD16 𝔸).parts) (.sum .unit .unit) AssnD16.top Fx.one

/-- `exit (ιl ())`, from any precondition: the type of the exit is `⊤`. -/
theorem exitL_der (P : CAssnD16 (thrD16 𝔸) [Ty.base SBase.lck]) :
    CDerOn9BA (specsD16 𝔸) (eff9BA 𝔸) (ax9BA 𝔸) (fun _ => CRuleD16.NoDet)
      (.reg .part (ltyTop (𝔸 := 𝔸)).wk exitL P Fx.one) := by
  unfold ltyTop exitL
  exact CDerOn9BA.exit (fun _ h => h) .part _ (Fx.le_refl _) fun _ _ _ => trivial

/-- `exit (ιr ())`, from any precondition. -/
theorem exitR_der (P : CAssnD16 (thrD16 𝔸) [Ty.base SBase.lck]) :
    CDerOn9BA (specsD16 𝔸) (eff9BA 𝔸) (ax9BA 𝔸) (fun _ => CRuleD16.NoDet)
      (.reg .part (ltyTop (𝔸 := 𝔸)).wk exitR P Fx.one) := by
  unfold ltyTop exitR
  exact CDerOn9BA.exit (fun _ h => h) .part _ (Fx.le_refl _) fun _ _ _ => trivial

/-- The trees of the two exits: they return the two values. -/
theorem den_exitL (γ : (modelD16 𝔸).env [Ty.base SBase.lck]) :
    (exitL (𝔸 := 𝔸)).den γ = Tree.ret (Sum.inl PUnit.unit) := by
  simp only [exitL, CTm9BA.den, ModelD16.val_lg, ModelD16.val]

theorem den_exitR (γ : (modelD16 𝔸).env [Ty.base SBase.lck]) :
    (exitR (𝔸 := 𝔸)).den γ = Tree.ret (Sum.inr PUnit.unit) := by
  simp only [exitR, CTm9BA.den, ModelD16.val_lg, ModelD16.val]

end

end Std

end SSA
