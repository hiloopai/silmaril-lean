module

public import Silmaril.SSA.SSAClosurePaths.Finite.Defs
import Silmaril.Proofs.SSA.SSAClosurePaths.Finite

/-! # Adequacy of finite observations with an exact ordered prefix -/

public section

namespace SSA.Closure.Paths.Machine

variable {M : Schema} {I : Runtime M} {A Z : Type}

theorem reaches_iff (g : Machine I A Z) (a : A) (w : Word I) (z : Head I Z) :
    g.Reaches a w z ↔ z ≠ .invalid ∧ g.run a w = z :=
  Proofs.reaches_iff g a w z

end SSA.Closure.Paths.Machine
