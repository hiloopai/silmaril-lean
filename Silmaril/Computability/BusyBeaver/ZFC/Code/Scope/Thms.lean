module

public import Silmaril.Computability.BusyBeaver.ZFC.Code.Scope.Defs
public import Silmaril.Logic.Halting.ZFC.Certificates.Godel.Effective.Formula.Thms
import Silmaril.Proofs.Computability.BusyBeaver.ZFCScopeCode

/-! # The explicit scope code agrees with the formula validator

Agreement holds for every raw code, including malformed syntax.
-/

public section

namespace Silmaril.Computability.BusyBeaver.ZFC.ScopeCode

open Silmaril.Logic.Halting.ZFC.Certificates

/-- The explicit code returns the encoded least scope computed by `Godel.requiredScope`. -/
theorem requiredScope_eval (code : Nat) :
    requiredScope.eval code = Part.some (Encodable.encode (Godel.requiredScope code)) :=
  Proofs.Computability.BusyBeaver.ZFC.ScopeCode.requiredScope_eval code

/-- On `pair scope code`, the explicit code returns zero exactly when `formulaWellScoped`
accepts, which by `formulaWellScoped_eq` is exactly when `decodeFormula` succeeds. -/
theorem wellScoped_eval (scope code : Nat) :
    wellScoped.eval (Nat.pair scope code) =
      Part.some (if Godel.formulaWellScoped scope code then 0 else 1) :=
  Proofs.Computability.BusyBeaver.ZFC.ScopeCode.wellScoped_eval scope code

end Silmaril.Computability.BusyBeaver.ZFC.ScopeCode
