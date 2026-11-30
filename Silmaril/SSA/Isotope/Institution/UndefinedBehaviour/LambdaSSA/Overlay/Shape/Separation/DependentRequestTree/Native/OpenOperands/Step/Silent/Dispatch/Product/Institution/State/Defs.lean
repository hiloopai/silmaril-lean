module

public import Silmaril.SSA.Isotope.Institution.UndefinedBehaviour.LambdaSSA.Overlay.Shape.Separation.DependentRequestTree.Native.OpenOperands.Step.Silent.Dispatch.Product.Institution.Defs

/-! # State renaming of deterministic coded models -/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.UB.Overlay.Shape.DependentRequestTree.NativeExtraction.OpenOperands.Silent.Dispatch

open Category.FiniteIteration hiding Table

universe u v w

variable {Φ : Type u} [HasTy Φ Syntax.Ty] {A : Syntax.Ty} {τ : Type w}

/-- Transport the handler along a state isomorphism. The caller, opcode,
typed operand and successful reply payload stay at their original types. -/
def CodedModel.renameState (M : CodedModel.{u,v} Φ A) (e : M.store ≃ τ) :
    CodedModel.{u,w} Φ A where
  store := τ
  caller := M.caller
  handler f arg s := (M.handler f arg (e.symm s)).mapState e

end Silmaril.Isotope.LambdaSSA.UB.Overlay.Shape.DependentRequestTree.NativeExtraction.OpenOperands.Silent.Dispatch
