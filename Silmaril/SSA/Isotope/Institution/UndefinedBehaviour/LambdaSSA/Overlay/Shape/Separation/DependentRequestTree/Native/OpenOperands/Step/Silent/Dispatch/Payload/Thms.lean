module

public import Silmaril.SSA.Isotope.Institution.UndefinedBehaviour.LambdaSSA.Overlay.Shape.Separation.DependentRequestTree.Native.OpenOperands.Step.Silent.Dispatch.Payload.Defs

import Silmaril.Proofs.SSA.Isotope.Institution.UndefinedBehaviour.LambdaSSA.Overlay.Shape.Separation.DependentRequestTree.Native.OpenOperands.Step.Silent.Dispatch.Payload.Steps

public section

namespace Silmaril.Isotope.LambdaSSA.UB.Overlay.Shape.DependentRequestTree.NativeExtraction.OpenOperands.Silent.Dispatch

open Silmaril.Isotope.LambdaSSA.UB.Overlay
open Silmaril.Isotope.LambdaSSA.UB.Overlay.Shape.Category.FiniteIteration hiding Row Table
open Silmaril.Isotope.LambdaSSA.UB.Overlay.Shape.DependentRequestTree.NativeExtraction.OpenOperands (Head StateTransition)
open Silmaril.Isotope.LambdaSSA.UB.Overlay.Shape.DependentRequestTree.NativeExtraction.OpenOperands.Silent.Dispatch
open Silmaril.Isotope.LambdaSSA.UB.Overlay.Shape.DependentRequestTree.NativeExtraction.OpenOperands.Payload (Exits)
open Syntax (Expr Bindings StatePrimitives model)

universe u v

variable {Φ : Type u} [HasTy Φ Syntax.Ty] {S : RequestSignature Φ}
  {R Γ : List Syntax.Ty} {X : Syntax.Ty} {σ : Type v}

/-- The packed row preserves the typed successor and retains its return expression. -/
theorem Row.nativeWithOutput_step (row : Row S R Γ) (output : Expr Γ X) (prim : StatePrimitives Φ σ)
    (env : Bindings Γ) (s : σ) :
    Overlay.denote (.native (row.nativeWithOutput output)) (model prim env).raw s =
      match row.step (fun _ => false) env with
      | .inl q => WithTop.some {Outcome.ret (Feedback.internal R (Exits X) q.1) q.2.val s}
      | .inr head =>
        match head.execute prim s with
        | .exit i _ t => WithTop.some {Feedback.external R (Exits X) (.ret i (output.eval env).val t)}
        | .repeat q t => WithTop.some {Outcome.ret (Feedback.internal R (Exits X) q.1) q.2.val t}
        | .fault t => WithTop.some {Outcome.fault t}
        | .diverge => WithTop.some {Outcome.diverge} :=
  Silmaril.Proofs.Isotope.LambdaSSA.UB.Overlay.Shape.DependentRequestTree.NativeExtraction.OpenOperands.Silent.Dispatch.Payload.row_step
    row output prim env s

end Silmaril.Isotope.LambdaSSA.UB.Overlay.Shape.DependentRequestTree.NativeExtraction.OpenOperands.Silent.Dispatch
