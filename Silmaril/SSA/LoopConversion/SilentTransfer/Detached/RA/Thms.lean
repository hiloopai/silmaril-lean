module

public import Silmaril.SSA.LoopConversion.SilentTransfer.Detached.Thms
public import Silmaril.SSA.LoopConversion.SilentTransfer.Directional.Thms

/-! Compare the two loop fillings in Neel Krishnaswami's release–acquire
semantics. This is an independent application of the existing SC bridge.
See [the notice](../../../../../../NOTICES/KrishnaswamiSSA/README.md)
and [the guide](../../../../../../docs/ssa/ssa-v2/comparisons/loop-detached.md). -/

public section

namespace SSA.LoopConversion.SilentTransfer

open Nom SepAlg Designated.SC Designated.Ref Labels
open Designated.SC.Std
open SSA.Std (sigD16)
open RunEffects.Judgment
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]
  {Γ : Ctx sigD16} {ξ : Comp Γ} {l k m m' : sigD16.LTy}
  {L : LTyR (thr A).parts Γ l} {K : LTyR (thr A).parts Γ k}
  {J : LTyR (thr A).parts Γ m} {J' : LTyR (thr A).parts Γ m'}
  {e : CTm (thr A) Γ ξ l (.lab k)} {h : CTm (thr A) Γ ξ m' (.lab m)}
  {t : CTm (thr A) Γ ξ (.prod k m) (.lab m)} {u : CTm (thr A) Γ ξ (.prod k m') (.lab m')}
  (ve : CValidLab L e K) (vt : CValidLab (.prod K J) t J) (vu : CValidLab (.prod K J') u J')
  (vh : CValidLab J' h J) (ph : Private h) (ends : Terminates J h)
  {Mem : Type} [NomSepAlg A Mem]

include ve vt vu vh ph ends

/-- Open order on the two fillings. Use with `loop_fillings` and `RAOpenRuns.holed`. -/
theorem backward_ra_of_detached (le : Ordered J (t.ssubst (Labels.edge h)) (h.ssubst u))
    (ok : ∀ γ o, DetachedBatches (supp γ) (postD J γ o) (t.den γ)) (R : RAV.Over (model A).Mt Mem) :
    RAOpenRuns.FillLe R (thr A).sem (Label.ty L J) ∅ (Label.fill (.fix e t)) (Label.fill (h.ssubst (.fix e u))) :=
  (RAOpenRuns.fillLe_iff R).mpr (Label.le_iff.mpr (backward_of_detached ve vt vu vh ph ends le ok))

/-- An equation at all open run-typed tests. Use `RAOpenRuns.Equation.closed`
for current closing starts and history-erased outcomes. -/
theorem simulation_ra_of_detached (sq : UniformDer.Square (PoolOrders.SC.Std.poolEq A) K J J' t u h)
    (ok : ∀ γ o, DetachedBatches (supp γ) (postD J γ o) (t.den γ)) (R : RAV.Over (model A).Mt Mem) :
    RAOpenRuns.Equation R (thr A).sem (Label.ty L J) ∅ (Label.fill (.fix e t)) (Label.fill (h.ssubst (.fix e u))) :=
  let q : CEqLabRuns (poolEqRuns A) L (.fix e t) (h.ssubst (.fix e u)) J :=
    PoolRelRuns.Lab.of_poolR (simulation_of_detached ve vt vu vh ph ends sq ok)
  RAOpenRuns.equation R (Label.valid_iff.mpr q.left) (Label.valid_iff.mpr q.right) (StandardClosedRuns.labelEquiv q)

end SSA.LoopConversion.SilentTransfer
