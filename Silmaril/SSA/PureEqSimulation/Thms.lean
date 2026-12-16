module

public import Silmaril.SSA.PureEqSimulation.Defs
import Silmaril.Proofs.SSA.PureEqSimulation.Bridge

/-! Pointwise equality under the exact premises bridges pure replay
and the algebraic simulation institution. -/

public section
namespace Silmaril.SSA.PureEqSimulation
open AlgebraicSimulation

variable {s : PureEq.Signature} {W E : Type} {ps : List (PureEq.Equation s)}
  {goal : PureEq.Equation s} {c : PureEq.Certificate}

/-- Restoring the original slots recovers the complete premise interpretation. -/

theorem atInput_model (m : PureEq.Model s) :
    atInput (model (W := W) (E := E) m) m.input = m := rfl

theorem eval_translate (M : Model (signature s) W E) (x : Inputs s) (a : PureEq.Term s) :
    (translate a).eval M.pure x = a.eval (atInput M x) :=
  Proofs.SSA.PureEqSimulation.eval_translate M x a

/-- One interpreter, one valuation and the caller's ordered premise list. -/
theorem checked_eq (ok : PureEq.check ps goal c = true)
    (M : Model (signature s) W E) (x : Inputs s) (hp : PureEq.Satisfies (atInput M x) ps) :
    (translate goal.lhs).eval M.pure x = (translate goal.rhs).eval M.pure x := by
  rw [eval_translate, eval_translate]
  exact PureEq.check_sound ok (atInput M x) hp

/-- The caller's input guard must imply all premises in this interpretation. -/
theorem checked_return (ok : PureEq.check ps goal c = true)
    (M : Model (signature s) W E) (guard : Inputs s → W → Prop)
    (hp : ∀ x w, guard x w → PureEq.Satisfies (atInput M x) ps) :
    Holds M ⟨guard, .returnTerm (translate goal.lhs), .returnTerm (translate goal.rhs)⟩ :=
  Holds.of_pointwise fun x w h => checked_eq ok M x (hp x w h)

/-- A premise is required only when the rewritten arm is selected.
Both arms are pure and total, so eager evaluation is safe here. -/
theorem checked_diamond {Z : Type} (ok : PureEq.check ps goal c = true)
    (M : Model (signature s) W E) (other : PureEq.Term s)
    (join : Term (signature s).pure (Word s) Z) (guard : Bool × Inputs s → W → Prop)
    (hp : ∀ x w, guard (true, x) w → PureEq.Satisfies (atInput M x) ps) :
    Holds M (diamond goal other join guard) :=
  Proofs.SSA.PureEqSimulation.diamond_eq M goal other join guard
    (fun x w h => checked_eq ok M x (hp x w h))

namespace Example

theorem accepted : PureEq.check [premise] rewriteArm certificate = true := by decide +kernel

theorem valid (M : Model (signature slots) W E) : Holds M (comparison admitted) := by
  apply checked_diamond accepted
  intro x w h e member
  cases List.mem_singleton.mp member; exact h rfl

-- The same proof cannot discharge its premise or select its own endpoints.
example : PureEq.check [] rewriteArm certificate = false := by decide +kernel

example : PureEq.check [premise] ⟨rewriteArm.rhs, rewriteArm.lhs⟩ certificate = false :=
  by decide +kernel

private def inputs (a b : BitVec 8) : Inputs slots := fun i => if i.val = 0 then a else b

private def concrete : Model (signature slots) Unit Empty :=
  model ⟨inputs 0 0, fun _ x => x + 1, fun _ x y => x + (y + y)⟩

private def test := comparison (W := Unit) admitted

example : test.guard (false, inputs 3 5) () := fun h => Bool.noConfusion h

example : (test.source.driver concrete).run 3 ((test.source.enter (false, inputs 3 5), ()), []) =
    some ((6, ()), []) := rfl

example : test.guard (true, inputs 3 3) () := fun _ => rfl

example : (test.target.driver concrete).run 1 ((test.target.enter (true, inputs 3 3), ()), []) =
    some ((11, ()), []) := rfl

-- With unequal inputs the right arm can return different values.
example : ¬ Holds concrete (comparison fun _ _ => True) := by
  intro h
  have bad := (h (true, inputs 3 5) () trivial).exit_eq
    (z := ((15, ()), [])) (y := ((13, ()), [])) ⟨3, rfl⟩ ⟨1, rfl⟩
  cases bad

end Example
end Silmaril.SSA.PureEqSimulation
