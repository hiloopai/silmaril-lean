module

public import Silmaril.Logic.Halting.ZFC.Certificates.Godel.Effective.Formula.Defs

/-! # Numeric checks for native hypothesis and equality reflexivity leaves -/

public section

namespace Silmaril.Logic.Halting.ZFC.Certificates.Godel

/-- A hypothesis leaf needs a well-scoped goal code present in the encoded context.
The caller supplies the context at the stated scope. -/
def checkHypothesis (scope : Nat) (context : List Nat) (goal : Nat) : Bool :=
  formulaWellScoped scope goal && decide (goal ∈ context)

/-- A reflexivity leaf needs an in-scope index and the code for equality of that index
with itself. Equality has formula tag two. -/
def checkReflexivity (scope index goal : Nat) : Bool :=
  decide (index < scope ∧ goal = 32 * Nat.pair index index + 2)

end Silmaril.Logic.Halting.ZFC.Certificates.Godel
