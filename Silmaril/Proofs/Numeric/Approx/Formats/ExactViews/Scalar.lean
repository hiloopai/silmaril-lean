module

public import Silmaril.Numeric.Approx.Formats.ExactViews.Defs
import Silmaril.Numeric.Ieee754.Precision.Binary.Thms
import Silmaril.Numeric.Ieee754.Precision.Extended80.Thms
import Silmaril.Numeric.Ieee754.Decimal.Thms

public section

namespace Silmaril.Proofs.Numeric.Approx.Formats.ExactViews

open Silmaril.Numeric Silmaril.Numeric.Approx Silmaril.Numeric.Approx.Formats
open Silmaril.Numeric.Ieee754

theorem binary_dyadic {F : Std.Interchange} (x : Binary F) : HasDyadicValue x.datum := by
  intro s m hm
  obtain ⟨n, e, -, -, rfl⟩ := (Precision.datum_finite hm).1
  let d := Exact.Dyadic.ofScaled (if s then -(n : ℤ) else n) e
  have hd : d.toRat = Std.signed s (n * 2 ^ e) := by
    cases s <;> simp [d, Std.signed, Exact.Dyadic.toRat_ofScaled]
  rw [← hd, Exact.Dyadic.ofRat?_toRat]
  rfl

theorem extended_dyadic (x : Supported80) : HasDyadicValue x.raw.datum := by
  intro s m hm
  rw [← Precision.Extended80.datum_dyadic hm, Exact.Dyadic.ofRat?_toRat]
  rfl

theorem dyadicDatum_rat (d : Std.Datum) (h : HasDyadicValue d) :
    (toGeneralExact (dyadicDatum d h) : General ℚ) = datumExact d := by
  cases d with
  | nan => rfl
  | inf s => cases s <;> rfl
  | fin s m =>
    have hv := (Exact.Dyadic.ofRat?_eq_some_iff _ _).mp (Option.some_get (h s m rfl)).symm
    exact congrArg (fun q : ℚ => WithNaN.num (Extended.finite q)) hv.symm

theorem decimalView_rat {F : DecimalFormat} (x : Decimal F) :
    (toGeneralExact (decimalView x) : General ℚ) = datumExact x.datum := by
  cases x with
  | nan => rfl
  | inf s => cases s <;> rfl
  | finite s n h =>
    have hv := Option.some.inj (Decimal.toExact?_finite s n h)
    exact congrArg (fun q : ℚ => WithNaN.num (Extended.finite q)) hv

end Silmaril.Proofs.Numeric.Approx.Formats.ExactViews
