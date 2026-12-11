module

public import Silmaril.Numeric.Exact.Thms
public import Silmaril.Numeric.DecimalText
public import Silmaril.Numeric.Ieee754.DecimalProperties

/-!
# Compatibility with existing rational interpretations

This module is opt-in. Neither the exact types nor their laws depend on IEEE
formats, text syntax, or rounding.
-/

public section

namespace Silmaril.Numeric.Exact

theorem Dyadic.toRat_eq_dyadic (m e : Int) :
    (Dyadic.ofScaled m e).toRat = Ieee754.Conformance.dyadic m e :=
  Dyadic.toRat_ofScaled m e

theorem Decimal.toRat_eq_number_value (x : Ieee754.Decimal.Number) :
    (Decimal.ofScaled x.coefficient x.exponent).toRat = x.value := rfl

theorem Decimal.toRat_eq_finish (coefficient fractional : Nat) (exponent : Int) :
    (Decimal.ofScaled coefficient (exponent - fractional)).toRat =
      DecimalText.finish coefficient fractional exponent := rfl

/-- The formatter's unsigned expansion agrees with the embedding at every exponent. -/
theorem Dyadic.toDecimal_eq_expansion (m : Nat) (e : Int) :
    (Dyadic.toDecimal (Dyadic.ofScaled m e)).toRat =
      (if e < 0 then Ieee754.Decimal.Number.mk (m * 5 ^ (-e).toNat) e
       else Ieee754.Decimal.Number.mk (m * 2 ^ e.toNat) 0).value := by
  rw [Ieee754.Decimal.dyadic_decimal_value, Dyadic.toRat_toDecimal, Dyadic.toRat_ofScaled,
    Int.cast_natCast]

end Silmaril.Numeric.Exact
