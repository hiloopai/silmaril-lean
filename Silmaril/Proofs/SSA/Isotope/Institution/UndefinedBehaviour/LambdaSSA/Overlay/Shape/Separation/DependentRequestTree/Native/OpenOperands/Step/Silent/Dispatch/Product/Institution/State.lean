module

public import Silmaril.SSA.Isotope.Institution.UndefinedBehaviour.LambdaSSA.Overlay.Shape.Separation.DependentRequestTree.Native.OpenOperands.Step.Silent.Dispatch.Product.Institution.State.Defs
import Silmaril.SSA.Isotope.Institution.UndefinedBehaviour.LambdaSSA.Overlay.Shape.Separation.DependentRequestTree.Native.OpenOperands.Step.Silent.Dispatch.Product.Institution.Thms
import Silmaril.SSA.Isotope.Institution.UndefinedBehaviour.LambdaSSA.Overlay.Shape.Separation.DependentRequestTree.Native.OpenOperands.Step.FixedCarrier.State.Thms

public section

namespace Silmaril.Proofs.Isotope.LambdaSSA.UB.Overlay.Shape.DependentRequestTree.NativeExtraction.OpenOperands.Silent.Dispatch.Institution

open Silmaril.Isotope
open Silmaril.Isotope.LambdaSSA.UB.Overlay
open Silmaril.Isotope.LambdaSSA.UB.Overlay.Shape.Category.FiniteIteration hiding Table
open Silmaril.Isotope.LambdaSSA.UB.Overlay.Shape.DependentRequestTree.NativeExtraction.OpenOperands.Silent.Dispatch

universe u v w

variable {Φ : Type u} [HasTy Φ Syntax.Ty] {A : Syntax.Ty} {L : List Syntax.Ty} {τ : Type w}

theorem sat_renameState (M : CodedModel.{u,v} Φ A) (e : M.store ≃ τ)
    (left right : CodedEntry Φ A L)
    (agrees : ∀ (entry : CodedEntry Φ A L), entry = left ∨ entry = right → ∀ s : M.store,
      denote entry.region ((M.renameState e).atEntry entry) (e s) =
        (denote entry.region (M.atEntry entry) s).mapState e) :
    (M.renameState e).Sat (.le left right) ↔ M.Sat (.le left right) := by
  rw [CodedModel.sat_le_iff, CodedModel.sat_le_iff]
  have atState (s : M.store) :
      denote left.region ((M.renameState e).atEntry left) (e s) ≤
        denote right.region ((M.renameState e).atEntry right) (e s) ↔
      denote left.region (M.atEntry left) s ≤ denote right.region (M.atEntry right) s := by
    rw [agrees left (.inl rfl), agrees right (.inr rfl)]
    exact Behaviour.mapState_le_iff e.toEmbedding _ _
  exact ⟨fun h s => (atState s).mp (h (e s)), fun h t =>
    e.apply_symm_apply t ▸ (atState (e.symm t)).mpr (h (e.symm t))⟩

end Silmaril.Proofs.Isotope.LambdaSSA.UB.Overlay.Shape.DependentRequestTree.NativeExtraction.OpenOperands.Silent.Dispatch.Institution
