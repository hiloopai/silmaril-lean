module

public import Silmaril.SSA.Isotope.Institution.UndefinedBehaviour.LambdaSSA.Overlay.Shape.Separation.DependentRequestTree.Native.OpenOperands.Step.Silent.Dispatch.Defs
public import Silmaril.SSA.Isotope.Institution.UndefinedBehaviour.LambdaSSA.Overlay.Shape.Separation.DependentRequestTree.Native.OpenOperands.Step.FixedCarrier.Payload.Defs

/-! # Typed return payloads for packed dispatcher rows -/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.UB.Overlay.Shape.DependentRequestTree.NativeExtraction.OpenOperands.Silent.Dispatch

open Category.FiniteIteration hiding Row Table
open CFG.Dependent (internal_type external_type exitLabel)
open OpenOperands.Payload (Exits exit_type)
open Syntax (Expr)

universe u

variable {Φ : Type u} [HasTy Φ Syntax.Ty] {S : RequestSignature Φ}
  {R Γ : List Syntax.Ty} {A B X : Syntax.Ty}

def payloadJumpArms (left right : Fin R.length)
    (onLeft : Expr (A :: Γ) (R.get left)) (onRight : Expr (B :: Γ) (R.get right)) :
    (i : Fin [A, B].length) → CFG.Dependent.Native.Typed Φ ([A, B].get i :: Γ) (R ++ Exits X) :=
  Fin.cases (motive := fun i => CFG.Dependent.Native.Typed Φ ([A, B].get i :: Γ) (R ++ Exits X))
    (CFG.Dependent.Native.jump (Feedback.internal R (Exits X) left) (internal_type left) onLeft)
    (fun i => by
      obtain rfl := Fin.eq_zero i
      exact CFG.Dependent.Native.jump (Feedback.internal R (Exits X) right) (internal_type right) onRight)

/-- Install the constructor expression at the returning row, where the
incoming packet and caller are both in scope. -/
def Row.nativeWithOutput (output : Expr Γ X) : Row S R Γ → CFG.Dependent.Native.Typed Φ Γ (R ++ Exits X)
  | .jump i arg => CFG.Dependent.Native.jump (Feedback.internal R (Exits X) i) (internal_type i) arg
  | .dispatch arg left right onLeft onRight =>
    let scrutinee := Syntax.Program.caseRegion (Φ := Φ) arg
    let arms := payloadJumpArms (X := X) left right onLeft onRight
    ⟨nativeLsubst scrutinee arms, nativeLsubst_hasType scrutinee arms⟩
  | .guarded (.exit i) =>
    CFG.Dependent.Native.jump (exitLabel R (Exits X) i) ((external_type (L := Exits X) i).trans (exit_type i)) output
  | .guarded .diverge => CFG.Dependent.Native.diverge
  | .guarded (.request f arg next typed) =>
    CFG.Dependent.Native.packedRequestTo f arg (S.target f) (fun i => Feedback.internal R (Exits X) (next i))
      (fun i => (internal_type (L := Exits X) (next i)).trans (typed i))

def Table.entryWithOutput (g : Table S R) :
    CFG.Dependent.Native.Typed Φ [R.get g.entry] (R ++ Exits X) :=
  CFG.Dependent.Native.jump (Feedback.internal R (Exits X) g.entry) (internal_type g.entry) (.var 0)

/-- Use the existing native feedback constructor and the original ordered
exit positions with a new payload type. -/
def Table.nativeWithOutput (g : Table S R)
    (output : (i : Fin R.length) → Expr [R.get i, R.get g.entry] X) :
    CFG.Dependent.Native.Typed Φ [R.get g.entry] (Exits X) :=
  let blocks i := (g.row i).nativeWithOutput (output i)
  ⟨nativeFeedback g.entryWithOutput blocks, nativeFeedback_hasType g.entryWithOutput blocks⟩

end Silmaril.Isotope.LambdaSSA.UB.Overlay.Shape.DependentRequestTree.NativeExtraction.OpenOperands.Silent.Dispatch
