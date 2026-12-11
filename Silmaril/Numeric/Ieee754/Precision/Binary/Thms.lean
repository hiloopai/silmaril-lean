module

public import Silmaril.Numeric.Ieee754.Precision.Thms
public import Silmaril.Numeric.Ieee754.Thms
import Silmaril.Proofs.Numeric.Ieee754.Precision.Binary.Product

/-! # Precision theorems for packed interchange values -/

public section

namespace Silmaril.Numeric.Ieee754.Precision

open Silmaril.Numeric.Ieee754.Std

/-- Finite packed operands satisfy both hypotheses of the value-level product theorems. -/
theorem datum_finite {F : Interchange} {a : Binary F} {s : Bool} {x : ℚ}
    (h : a.datum = .fin s x) : F.fmt.grid.Rep x ∧ x ≤ F.fmt.maxFinite :=
  Proofs.Numeric.Ieee754.Precision.datum_finite h

/-- The decoded nearest-even conversion agrees with pure rational grid rounding. -/
theorem ofRatWith_error {F : Interchange} (q : ℚ) (hm : |q| ≤ F.fmt.maxFinite) :
    let s := decide (q < 0)
    let r := nearest F.fmt s |q|
    (Binary.ofRatWith (F := F) .nearestTiesToEven q).value.datum = .fin s r ∧
      |r - abs q| ≤ errorBound F.fmt |q| :=
  finite_error (abs_nonneg q) hm (Binary.ofRatWith_spec .nearestTiesToEven q)

/-- Computing the product in binary128 and converting the packed result to
binary64 preserves the complete direct result (bits and flags). The final
rounding may underflow or overflow. -/
theorem mulWith_via_binary128 {a b : Binary64} {s t : Bool} {x y : ℚ}
    (ha : a.datum = .fin s x) (hb : b.datum = .fin t y) (first last : RoundingMode) :
    let wide := Binary.deliver .binary128 first (exactMul a.datum b.datum)
    wide.flags = {} ∧
      Binary.deliver .binary64 last (exactConvert wide.value.datum) = Binary.mulWith last a b :=
  Proofs.Numeric.Ieee754.Precision.mulWith_via_binary128 ha hb first last

end Silmaril.Numeric.Ieee754.Precision
