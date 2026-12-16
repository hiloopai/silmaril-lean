module

public import Silmaril.SSA.PureEq.Defs

public section

namespace Silmaril.Proofs.SSA.PureEq

open Silmaril.SSA.PureEq

theorem sound {s : Signature} {ps : List (Equation s)} {a b : Term s}
    (h : Derives ps a b) (m : Model s) (hp : Satisfies m ps) :
    a.eval m = b.eval m := by
  induction h with
  | premise e he => exact hp e he
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | unary i _ ih => exact congrArg (m.unary i) ih
  | binary op _ _ ih₁ ih₂ => simp only [Term.eval, ih₁, ih₂]
  | xorSelf => exact BitVec.xor_self
  | addZero => exact BitVec.add_zero _

end Silmaril.Proofs.SSA.PureEq
