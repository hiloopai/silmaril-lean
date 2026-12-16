module

public import Silmaril.SSA.PureEqSimulation.Defs

public section
namespace Silmaril.Proofs.SSA.PureEqSimulation
open Silmaril.SSA Silmaril.SSA.PureEqSimulation Silmaril.SSA.AlgebraicSimulation

variable {s : PureEq.Signature} {W E : Type} (M : Model (signature s) W E) (x : Inputs s)

private theorem binary_eval (op : PureEq.Binary s) (a b : Word s) :
    M.pure (Op.binary op) (a, b, ()) = op.eval (atInput M x) a b := by
  cases op with
  | add => exact M.lawful _ (Or.inl rfl) (a, b) trivial
  | xor => exact M.lawful _ (Or.inr rfl) (a, b) trivial
  | symbol _ => rfl

theorem eval_translate (a : PureEq.Term s) :
    (translate a).eval M.pure x = a.eval (atInput M x) := by
  induction a with
  | input _ | zero => rfl
  | unary i a ih => exact congrArg ((atInput M x).unary i) ih
  | binary op a b ha hb =>
    exact (binary_eval M x op _ _).trans (congrArg₂ (op.eval (atInput M x)) ha hb)

end Silmaril.Proofs.SSA.PureEqSimulation
