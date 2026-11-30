module

public import Silmaril.SSA.Isotope.Institution.UndefinedBehaviour.LambdaSSA.Overlay.Shape.Separation.DependentRequestTree.Native.OpenOperands.Step.Silent.Dispatch.Payload.Defs
import Silmaril.SSA.Isotope.Institution.UndefinedBehaviour.LambdaSSA.Overlay.Shape.Category.Iteration.Finite.CFG.Thms
import Silmaril.SSA.Isotope.Institution.UndefinedBehaviour.LambdaSSA.Overlay.Shape.Category.Iteration.Finite.CFG.Dependent.Native.Thms
import Silmaril.SSA.Isotope.Institution.UndefinedBehaviour.LambdaSSA.Overlay.Shape.Category.Iteration.Finite.CFG.Dependent.Thms
import Silmaril.SSA.Isotope.Institution.UndefinedBehaviour.LambdaSSA.Overlay.Shape.Category.Iteration.Finite.Syntax.Thms
import Silmaril.SSA.Isotope.Institution.UndefinedBehaviour.LambdaSSA.Overlay.Shape.Category.Iteration.Finite.Thms

public section

namespace Silmaril.Proofs.Isotope.LambdaSSA.UB.Overlay.Shape.DependentRequestTree.NativeExtraction.OpenOperands.Silent.Dispatch.Payload

open Silmaril.Isotope
open Silmaril.Isotope.LambdaSSA.UB.Overlay
open Silmaril.Isotope.LambdaSSA.UB.Overlay.Shape.Category (splitPayload)
open Silmaril.Isotope.LambdaSSA.UB.Overlay.Shape.Category.FiniteIteration hiding Row Table
open Silmaril.Isotope.LambdaSSA.UB.Overlay.Shape.DependentRequestTree (RequestSignature)
open Silmaril.Isotope.LambdaSSA.UB.Overlay.Shape.DependentRequestTree.NativeExtraction.OpenOperands (Head StateTransition blockPoint)
open Silmaril.Isotope.LambdaSSA.UB.Overlay.Shape.DependentRequestTree.NativeExtraction.OpenOperands.Silent.Dispatch
open Silmaril.Isotope.LambdaSSA.UB.Overlay.Shape.DependentRequestTree.NativeExtraction.OpenOperands.Payload (Exits exit_type)
open CFG.Dependent (Packet internal_type external_type exitLabel unpack)
open Syntax (Expr Payload Bindings StatePrimitives model)

universe u v

variable {Φ : Type u} [HasTy Φ Syntax.Ty] {S : RequestSignature Φ}
  {R Γ : List Syntax.Ty} {X A B : Syntax.Ty} {σ : Type v}

private theorem cast_value {A B : Syntax.Ty} (h : A = B) (a : Payload A) :
    (cast (congrArg Payload h) a).val = a.val := by cases h; rfl

private theorem dispatch_step (prim : StatePrimitives Φ σ) (env : Bindings Γ) (s : σ)
    (output : Expr Γ X) (arg : Expr Γ (.coprod A B)) (left right : Fin R.length)
    (onLeft : Expr (A :: Γ) (R.get left)) (onRight : Expr (B :: Γ) (R.get right)) :
    denote (.native ((Row.dispatch arg left right onLeft onRight : Row S R Γ).nativeWithOutput output))
      (model prim env).raw s =
      match splitPayload (arg.eval env) with
      | .inl a => WithTop.some {Outcome.ret (Feedback.internal R (Exits X) left) (onLeft.eval (env.push a)).val s}
      | .inr b => WithTop.some {Outcome.ret (Feedback.internal R (Exits X) right) (onRight.eval (env.push b)).val s} := by
  rw [Row.nativeWithOutput, ← denote_native_lsubst]
  change (denote (.native (Syntax.Program.caseRegion arg)) (model prim env).raw s).bind _ = _
  rw [Syntax.observe_case]
  cases splitPayload (arg.eval env) with
  | inl a =>
    rw [Syntax.singleton_return_bind, Syntax.denote_push]
    exact CFG.observe_jump prim (env.push a) (Feedback.internal R (Exits X) left) (internal_type left) onLeft s
  | inr b =>
    rw [Syntax.singleton_return_bind, Syntax.denote_push]
    exact CFG.observe_jump prim (env.push b) (Feedback.internal R (Exits X) right) (internal_type right) onRight s

theorem row_step (row : Row S R Γ) (output : Expr Γ X) (prim : StatePrimitives Φ σ)
    (env : Bindings Γ) (s : σ) :
    denote (.native (row.nativeWithOutput output)) (model prim env).raw s =
      match row.step (fun _ => false) env with
      | .inl q => WithTop.some {Outcome.ret (Feedback.internal R (Exits X) q.1) q.2.val s}
      | .inr head =>
        match head.execute prim s with
        | .exit i _ t => WithTop.some {Feedback.external R (Exits X) (.ret i (output.eval env).val t)}
        | .repeat q t => WithTop.some {Outcome.ret (Feedback.internal R (Exits X) q.1) q.2.val t}
        | .fault t => WithTop.some {Outcome.fault t}
        | .diverge => WithTop.some {Outcome.diverge} := by
  cases row with
  | jump i arg =>
    exact CFG.observe_jump prim env (Feedback.internal R (Exits X) i) (internal_type i) arg s
  | dispatch arg left right onLeft onRight =>
    rw [dispatch_step (S := S)]
    simp only [Row.step]
    cases splitPayload (arg.eval env) <;> rfl
  | guarded row =>
    cases row with
    | exit i =>
      exact CFG.observe_jump prim env (exitLabel R (Exits X) i)
        ((external_type (L := Exits X) i).trans (exit_type i)) output s
    | diverge => exact CFG.Dependent.Native.observe_diverge prim env s
    | request f arg next typed =>
      let target (i : Fin (S.replies f).length) := Feedback.internal R (Exits X) (next i)
      let types (i : Fin (S.replies f).length) := (internal_type (L := Exits X) (next i)).trans (typed i)
      change Shape.denote (.native (CFG.Dependent.Native.packedRequestTo f arg (S.target f) target types))
        (model prim env) s = _
      rw [← CFG.Dependent.Native.packedRequestTo_agrees, CFG.Dependent.observe_packedRequestTo]
      simp only [Row.step, Shape.DependentRequestTree.NativeExtraction.OpenOperands.Silent.evalHead, Head.execute]
      cases prim f (arg.eval env) s with
      | ret a t =>
        let reply := unpack (cast (congrArg Payload (S.target f)) a)
        exact congrArg (fun v : Value Unit => WithTop.some ({Outcome.ret (target reply.1) v t} : Set _))
          (cast_value (typed reply.1).symm reply.2).symm
      | fault | diverge => rfl

end Silmaril.Proofs.Isotope.LambdaSSA.UB.Overlay.Shape.DependentRequestTree.NativeExtraction.OpenOperands.Silent.Dispatch.Payload
