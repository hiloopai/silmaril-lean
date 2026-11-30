module

public import Silmaril.Logic.Halting.ZFC.Certificates.Godel.Effective.Substitution.Defs
public import Silmaril.Logic.Halting.ZFC.Certificates.Godel.Effective.Formula.Defs

/-! # Numeric premises for the native binding rules

Each function checks the local conclusion and returns the context or formula codes
to pass to the checker for the corresponding premises. The caller checks those
premises recursively.
-/

public section

namespace Silmaril.Logic.Halting.ZFC.Certificates.Godel

/-- Universal introduction passes the body to the checker in the weakened context. -/
def allIntroPremise (scope : Nat) (context : List Nat) (goal : Nat) :
    Option (List Nat × Nat) :=
  if goal % 32 = 9 ∧ formulaWellScoped scope goal = true then
    (weakenContext scope context).map fun widened => (widened, goal / 32)
  else none

/-- Universal elimination checks that the requested conclusion is the given instantiation.
Its premise is the universal closure of the supplied body. -/
def allElimPremise (scope body index goal : Nat) : Option Nat :=
  if instantiateCode scope index body = some goal then some (32 * body + 9) else none

/-- Existential introduction checks the instantiated body in the original context. -/
def exIntroPremise (scope index goal : Nat) : Option Nat :=
  if goal % 32 = 10 then instantiateCode scope index (goal / 32) else none

/-- Existential elimination checks the existential premise in the original context.
The second premise uses the body as a new hypothesis, with the old context and goal weakened. -/
def exElimPremises (scope : Nat) (context : List Nat) (body goal : Nat) :
    Option (Nat × List Nat × Nat) :=
  if formulaWellScoped (scope + 1) body = true then
    (weakenContext scope context).bind fun widened =>
      (weakenCode scope goal).map fun conclusion => (32 * body + 10, body :: widened, conclusion)
  else none

/-- Equality substitution checks the target instantiation and requests the equality
and the source instantiation as its two premises. -/
def eqSubPremises (scope body x y goal : Nat) : Option (Nat × Nat) :=
  if instantiateCode scope y body = some goal then
    (instantiateCode scope x body).map fun source => (32 * Nat.pair x y + 2, source)
  else none

end Silmaril.Logic.Halting.ZFC.Certificates.Godel
