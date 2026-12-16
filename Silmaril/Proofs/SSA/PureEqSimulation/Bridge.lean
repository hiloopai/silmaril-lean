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

open Silmaril.SSA.AlgebraicExamples.Diamond

theorem diamond_eq {Z : Type} (goal : PureEq.Equation s) (other : PureEq.Term s)
    (join : Term (signature s).pure (Word s) Z) (guard : Bool × Inputs s → W → Prop)
    (eq : ∀ i w, guard (true, i) w →
      (translate goal.lhs).eval M.pure i = (translate goal.rhs).eval M.pure i) :
    Holds M (diamond goal other join guard) := by
  rintro ⟨b, i⟩ w h
  let arm := fun b : Bool => translate (if b then goal.lhs else other)
  apply (valid arm join M (b, i) w trivial).trans
  cases b with
  | false =>
    exact Simulates.of_exit (z := ((join.eval M.pure ((translate other).eval M.pure i), w), []))
      ⟨1, rfl⟩ ⟨1, rfl⟩
  | true =>
    refine Simulates.of_exit (z := ((join.eval M.pure ((translate goal.lhs).eval M.pure i), w), []))
      ⟨1, rfl⟩ ?_
    rw [eq i w h]
    exact ⟨1, rfl⟩

end Silmaril.Proofs.SSA.PureEqSimulation
