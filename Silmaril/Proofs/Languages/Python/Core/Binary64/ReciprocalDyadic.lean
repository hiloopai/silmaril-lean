module

public import Silmaril.Languages.Python.Core.Binary64.Defs

public section
namespace Silmaril.Proofs.Languages.Python.Core.Binary64

open Silmaril.Languages.Python.Core.Binary64
open Silmaril.Numeric.Ieee754 (F64)

/-- Successful admission carries the checked domain and exact decoded value. -/
theorem reciprocalDyadic_exact {base exponent : Int} {result : F64.Finite}
    (checked : reciprocalDyadic? base exponent = some result) :
    reciprocalDyadicProfile base exponent ∧ result.val.toRat? = some (reciprocalDyadicValue base exponent) := by
  unfold reciprocalDyadic? at checked
  split at checked
  · rename_i bounded
    unfold encodeExact? at checked
    exact ⟨bounded, beq_iff_eq.mp (Option.filter_eq_some_iff.mp checked).2⟩
  · contradiction

end Silmaril.Proofs.Languages.Python.Core.Binary64
