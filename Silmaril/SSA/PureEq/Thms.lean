module

public import Silmaril.SSA.PureEq.Defs
import Silmaril.Proofs.SSA.PureEq.Sound

/-! # Pointwise soundness of pure SSA equality replay -/

public section

namespace Silmaril.SSA.PureEq

variable {s : Signature} {ps : List (Equation s)} {a b : Term s}
variable {goal : Equation s} {c : Certificate}

/-- Interpret a derivation in any model satisfying the caller's premises. -/
theorem Derives.sound (h : Derives ps a b) (m : Model s) (hp : Satisfies m ps) :
    a.eval m = b.eval m :=
  Silmaril.Proofs.SSA.PureEq.sound h m hp

/-- Successful replay constructs a derivation for the independently specified endpoints. -/
theorem check_derives (h : check ps goal c = true) : Derives ps goal.lhs goal.rhs :=
  ((replay ps goal c).get h).down

/-- A successful check proves pointwise equality. A premise is never discharged by search. -/
theorem check_sound (h : check ps goal c = true) (m : Model s) (hp : Satisfies m ps) :
    goal.Holds m :=
  (check_derives h).sound m hp

/-- A premise-free optimization preserves the output in every interpretation. -/
theorem check_closed (h : check [] goal c = true) (m : Model s) : goal.Holds m :=
  check_sound h m (by simp [Satisfies])

end Silmaril.SSA.PureEq
