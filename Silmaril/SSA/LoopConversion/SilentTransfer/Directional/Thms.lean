module

public import Silmaril.SSA.LoopConversion.SilentTransfer.Single.Thms
import Silmaril.Proofs.SSA.LoopConversion.SilentTransfer.Directional

/-!
# One-way refinement of threaded loops

Neel Krishnaswami proposed case (c) in SSA-v2, `notes/concurrent/ghost.md`
at `40205948`. This independent proof uses his one-way SC iteration theorem
and the standard stages available at `7f394f5c`.
See [the notice](../../../../../NOTICES/KrishnaswamiSSA/README.md)
and [the guide](../../../../../docs/ssa/ssa-v2/comparisons/loop-directional.md).
-/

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
  (vh : CValidLab J' h J) (ph : Private h) (ends : Terminates J h) (one : Single J h)

include ve vt vu vh

/-- Both fillings have the return post of the exit, independently of any comparison. -/
theorem loop_fillings :
    V4b3f8f5b.SC.Pool.Fill.HasRuns (model A).Mt (thr A).sem (Label.ty L J) ∅ (Label.fill (.fix e t)) ∧
    V4b3f8f5b.SC.Pool.Fill.HasRuns (model A).Mt (thr A).sem (Label.ty L J) ∅ (Label.fill (h.ssubst (.fix e u))) :=
  let pair := Proofs.loop_refl ve vt vu vh
  ⟨Label.valid_iff.mpr (PoolRelRuns.Lab.valid (PoolRelRuns.Lab.of_poolR pair.1)),
    Label.valid_iff.mpr (PoolRelRuns.Lab.valid (PoolRelRuns.Lab.of_poolR pair.2))⟩

include ph ends one

/-- The original loop refines the converted loop given just that direction for the rounds. -/
theorem backward_of_single (le : Ordered J (t.ssubst (Labels.edge h)) (h.ssubst u)) :
    Ordered J (.fix e t) (h.ssubst (.fix e u)) :=
  Proofs.backward_of_single ve vt vu vh ph ends one le

variable {Mem : Type} [NomSepAlg A Mem]

/-- Use with `loop_fillings` and `RAOpenRuns.holed` in run-typed programs. -/
theorem backward_ra_of_single (le : Ordered J (t.ssubst (Labels.edge h)) (h.ssubst u))
    (R : RAV.Over (model A).Mt Mem) :
    RAOpenRuns.FillLe R (thr A).sem (Label.ty L J) ∅ (Label.fill (.fix e t)) (Label.fill (h.ssubst (.fix e u))) :=
  (RAOpenRuns.fillLe_iff R).mpr (Label.le_iff.mpr (backward_of_single ve vt vu vh ph ends one le))

/-- One-way inclusion of closed RA outcomes from current starts, erasing histories. -/
theorem backward_ra_closed_of_single (le : Ordered J (t.ssubst (Labels.edge h)) (h.ssubst u))
    (R : RAV.Over (model A).Mt Mem) :
    RARunContexts.CtxLe R (thr A).sem (Label.ty L J) ∅ (Label.fill (.fix e t)) (Label.fill (h.ssubst (.fix e u))) :=
  let pair := loop_fillings ve vt vu vh
  RAOpenRuns.closed (thr A).sem_smul (Model.mt_not_blocked not_blocked)
    (backward_ra_of_single ve vt vu vh ph ends one le R) pair.1 pair.2

end SSA.LoopConversion.SilentTransfer
