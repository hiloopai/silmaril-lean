module

public import Silmaril.SSA.Isotope.Institution.UndefinedBehaviour.LambdaSSA.Overlay.Shape.Separation.DependentRequestTree.Native.OpenOperands.Step.Silent.Dispatch.Product.Institution.State.Defs
public import Silmaril.SSA.Isotope.Institution.UndefinedBehaviour.LambdaSSA.Overlay.Shape.Separation.DependentRequestTree.Native.OpenOperands.Step.Silent.Dispatch.Product.Institution.Thms
import Silmaril.Proofs.SSA.Isotope.Institution.UndefinedBehaviour.LambdaSSA.Overlay.Shape.Separation.DependentRequestTree.Native.OpenOperands.Step.Silent.Dispatch.Product.Institution.State

public section

namespace Silmaril.Isotope.LambdaSSA.UB.Overlay.Shape.DependentRequestTree.NativeExtraction.OpenOperands.Silent.Dispatch

open Category.FiniteIteration hiding Table

universe u v w

variable {Φ : Type u} [HasTy Φ Syntax.Ty] {A : Syntax.Ty} {L : List Syntax.Ty} {τ : Type w}

@[simp] theorem CodedModel.renameState_handler (M : CodedModel.{u,v} Φ A) (e : M.store ≃ τ)
    (f : Φ) (arg : Syntax.Payload (instrSrc f)) (s : M.store) :
    (M.renameState e).handler f arg (e s) = (M.handler f arg s).mapState e := by
  change (M.handler f arg (e.symm (e s))).mapState e = _
  rw [e.symm_apply_apply]

/-- If both endpoint denotations commute with state renaming, the existing
refinement sentence is preserved and reflected. Surjectivity covers every
initial state of the renamed model. -/
theorem CodedModel.sat_renameState_iff (M : CodedModel.{u,v} Φ A) (e : M.store ≃ τ)
    (left right : CodedEntry Φ A L)
    (agrees : ∀ (entry : CodedEntry Φ A L), entry = left ∨ entry = right → ∀ s : M.store,
      Overlay.denote entry.region ((M.renameState e).atEntry entry) (e s) =
        (Overlay.denote entry.region (M.atEntry entry) s).mapState e) :
    (M.renameState e).Sat (.le left right) ↔ M.Sat (.le left right) :=
  Silmaril.Proofs.Isotope.LambdaSSA.UB.Overlay.Shape.DependentRequestTree.NativeExtraction.OpenOperands.Silent.Dispatch.Institution.sat_renameState
    M e left right agrees

end Silmaril.Isotope.LambdaSSA.UB.Overlay.Shape.DependentRequestTree.NativeExtraction.OpenOperands.Silent.Dispatch
