module

public import Silmaril.Numeric.Approx.Formats.ExactViews.Defs
public import Silmaril.Numeric.Approx.Formats.Thms
import Silmaril.Numeric.Ieee754.DoubleDouble.Thms
import Silmaril.Proofs.Numeric.Approx.Formats.ExactViews.Scalar
import Silmaril.Proofs.Numeric.Approx.Formats.ExactViews.Conversion

/-! # Executable exact views and checked conversion budgets -/

@[expose] public section

namespace Silmaril.Numeric.Approx.Formats

open Ieee754

theorem binary_dyadic {F : Std.Interchange} (x : Binary F) : HasDyadicValue x.datum :=
  Proofs.Numeric.Approx.Formats.ExactViews.binary_dyadic x

theorem extended_dyadic (x : Supported80) : HasDyadicValue x.raw.datum :=
  Proofs.Numeric.Approx.Formats.ExactViews.extended_dyadic x

theorem dyadicDatum_rat (d : Std.Datum) (h : HasDyadicValue d) :
    (toGeneralExact (dyadicDatum d h) : General ℚ) = datumExact d :=
  Proofs.Numeric.Approx.Formats.ExactViews.dyadicDatum_rat d h

theorem decimalView_rat {F : DecimalFormat} (x : Ieee754.Decimal F) :
    (toGeneralExact (decimalView x) : General ℚ) = datumExact x.datum :=
  Proofs.Numeric.Approx.Formats.ExactViews.decimalView_rat x

theorem dyadicDatum_coherent (d : Std.Datum) (h : HasDyadicValue d) :
    toValue (dyadicDatum d h) = toValue d := by
  rw [← GeneralExactView.coherent (κ := ℚ) (dyadicDatum d h), dyadicDatum_rat]
  rfl

instance (F : Std.Interchange) : GeneralExactView (Binary F) Dyadic :=
  ⟨fun x => dyadicDatum x.datum (binary_dyadic x), fun _ => dyadicDatum_coherent _ _⟩

instance : GeneralExactView F32 Dyadic :=
  ⟨fun x => toGeneralExact (Binary32.equivF32.symm x),
    fun x => GeneralExactView.coherent (κ := Dyadic) (Binary32.equivF32.symm x)⟩
instance : GeneralExactView F64 Dyadic :=
  ⟨fun x => toGeneralExact (Binary64.equivF64.symm x),
    fun x => GeneralExactView.coherent (κ := Dyadic) (Binary64.equivF64.symm x)⟩
instance : GeneralExactView Supported80 Dyadic :=
  ⟨fun x => dyadicDatum x.raw.datum (extended_dyadic x), fun _ => dyadicDatum_coherent _ _⟩

/-- Explicit composition through the core's exact decimal embedding. Only the
carriers below register this composition with instance search. -/
@[instance_reducible] def decimalViaDyadic (α : Type*) [GeneralView α] [GeneralExactView α Dyadic] :
    GeneralExactView α Exact.Decimal where
  toGeneralExact x := toGeneralExact (toGeneralExact x : General Dyadic)
  coherent x := (GeneralExactView.coherent (κ := Exact.Decimal)
    (toGeneralExact x : General Dyadic)).trans (GeneralExactView.coherent (κ := Dyadic) x)

instance (F : Std.Interchange) : GeneralExactView (Binary F) Exact.Decimal :=
  decimalViaDyadic (Binary F)
instance : GeneralExactView F32 Exact.Decimal := decimalViaDyadic F32
instance : GeneralExactView F64 Exact.Decimal := decimalViaDyadic F64
instance : GeneralExactView Supported80 Exact.Decimal := decimalViaDyadic Supported80

instance (F : DecimalFormat) : GeneralExactView (Ieee754.Decimal F) Exact.Decimal where
  toGeneralExact := decimalView
  coherent x := by
    rw [← GeneralExactView.coherent (κ := ℚ) (decimalView x), decimalView_rat]
    rfl

namespace FiniteDoubleDouble

theorem ofRaw?_eq_some_iff (x : DoubleDouble) (y : FiniteDoubleDouble) :
    ofRaw? x = some y ↔ x = y.raw :=
  Proofs.Numeric.Approx.Formats.ExactViews.ofRaw?_eq_some_iff x y

theorem ofRaw?_eq_none_iff (x : DoubleDouble) :
    ofRaw? x = none ↔ DoubleDouble.value? x.hi = none ∨ DoubleDouble.value? x.lo = none :=
  Proofs.Numeric.Approx.Formats.ExactViews.ofRaw?_eq_none_iff x

theorem raw_toRat? (x : FiniteDoubleDouble) : x.raw.toRat? = some x.toRat :=
  (Option.some_get x.valid).symm

theorem dyadic_valid (x : FiniteDoubleDouble) : x.raw.toDyadic?.isSome := by
  rw [← Option.isSome_map (f := Dyadic.toRat), x.raw.dyadic_value]
  exact x.valid

def toDyadic (x : FiniteDoubleDouble) : Dyadic := x.raw.toDyadic?.get x.dyadic_valid

theorem raw_toDyadic? (x : FiniteDoubleDouble) : x.raw.toDyadic? = some x.toDyadic :=
  (Option.some_get x.dyadic_valid).symm

theorem dyadic_rat (x : FiniteDoubleDouble) : x.toDyadic.toRat = x.toRat :=
  Proofs.Numeric.Approx.Formats.ExactViews.dyadic_rat x x.raw_toDyadic?

instance : ExactView FiniteDoubleDouble Dyadic :=
  ⟨toDyadic, fun x => congrArg (fun q : ℚ => (q : ℝ)) x.dyadic_rat⟩
instance : ExactView FiniteDoubleDouble Exact.Decimal :=
  ⟨fun x => Exact.Dyadic.toDecimal x.toDyadic, fun x => ExactView.coherent (κ := Dyadic) x⟩

theorem raw_toDecimal? (x : FiniteDoubleDouble) :
    x.raw.toDecimal? = some (toExact x : Exact.Decimal) := by
  rw [DoubleDouble.toDecimal?, x.raw_toDyadic?]
  rfl

end FiniteDoubleDouble

/-- Checked conversion with a half-subnormal error floor. No uniform grid or
precision is assigned to a pair. -/
theorem doubleDouble_error :
    ErrorContract (fun q => (DoubleDouble.Checked.ofRat q).value.bind FiniteDoubleDouble.ofRaw?)
      (fun q => |q| ≤ Std.Interchange.binary64.fmt.maxFinite) id
      (fun q => max ((2 : ℚ) ^ (-106 : ℤ) * |q|) ((2 : ℚ) ^ (-1075 : ℤ))) :=
  Proofs.Numeric.Approx.Formats.ExactViews.doubleDouble_error

/-- All five modes with gradual underflow and a finite input range. -/
theorem decimal_error (F : DecimalFormat) (mode : RoundingMode) :
    ErrorContract (fun q => some (Ieee754.Decimal.ofRatWith (F := F) mode q).value)
      (fun q => |q| ≤ F.maxFinite.value) id (decimalBudget F mode) :=
  Proofs.Numeric.Approx.Formats.ExactViews.decimal_error F mode

end Silmaril.Numeric.Approx.Formats
