module

public import Silmaril.Logic.Halting.ZFC.Certificates.Godel.Effective.Formula.Defs
public import Mathlib.Computability.Primrec.List
import Silmaril.Proofs.Logic.Halting.ZFC.Certificates.FormulaScope

public section

namespace Silmaril.Logic.Halting.ZFC.Certificates.Godel

/-- The least-scope computation on raw formula codes is primitive recursive. -/
theorem requiredScope_prim : Primrec requiredScope :=
  Silmaril.Proofs.Logic.Halting.ZFC.Certificates.Godel.requiredScope_prim

/-- The input scope and formula code can both vary. -/
theorem formulaWellScoped_prim : Primrec₂ formulaWellScoped :=
  Silmaril.Proofs.Logic.Halting.ZFC.Certificates.Godel.formulaWellScoped_prim

/-- The numeric validator accepts exactly the inputs accepted by the native formula decoder. -/
theorem formulaWellScoped_eq (scope code : Nat) :
    formulaWellScoped scope code = (decodeFormula scope code).isSome :=
  Silmaril.Proofs.Logic.Halting.ZFC.Certificates.Godel.formulaWellScoped_eq scope code

end Silmaril.Logic.Halting.ZFC.Certificates.Godel
