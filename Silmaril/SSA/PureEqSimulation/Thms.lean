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

end Silmaril.SSA.PureEqSimulation
