module

public import Silmaril.Numeric.Approx.Formats.Defs
public import Silmaril.Numeric.Approx.Core.Thms
public import Silmaril.Numeric.FixedPoint.Thms
public import Silmaril.Numeric.Ieee754.Precision.Defs
public import Silmaril.Numeric.Ieee754.Thms
import Silmaril.Proofs.Numeric.Approx.Formats.Grid
import Silmaril.Proofs.Numeric.Approx.Formats.Encoding
import Silmaril.Proofs.Numeric.Approx.Formats.Values
import Silmaril.Proofs.Numeric.Approx.Formats.Image
import Silmaril.Proofs.Numeric.Approx.Formats.Rounding

/-! # Numerical observations, finite images and conditional conversion error -/

@[expose] public section

namespace Silmaril.Numeric.Approx.Formats

open Ieee754 Ieee754.Std

namespace Floating

variable {f : Floating} {q : ℚ}

theorem quantum_pos (f : Floating) (e : ℤ) : 0 < f.quantum e :=
  Proofs.Numeric.Approx.Formats.quantum_pos f e

theorem digitsAt_le (f : Floating) (e : ℤ) : f.digitsAt e ≤ f.precision := by
  unfold digitsAt
  split <;> omega

theorem digitsAt_full (f : Floating) (e : ℤ) :
    f.digitsAt e = f.precision ↔ f.emin ≤ e ∧ e ≤ f.emax :=
  Proofs.Numeric.Approx.Formats.digitsAt_full f e

/-- Even at the finest allowed quantum the coefficient fits the dynamic capacity. -/
theorem significand_lt {n : ℕ} {e k : ℤ} (hn : n < f.limit) (hk : f.qmin ≤ k)
    (he : f.qmin ≤ e) (he' : e ≤ f.emax) (hx : (n : ℚ) * f.quantum k < f.quantum (e + 1)) :
    n < f.radix ^ f.digitsAt e :=
  Proofs.Numeric.Approx.Formats.significand_lt hn hk he he' hx

theorem Contains.magnitude_le (h : f.Contains q) : |q| ≤ f.maxFinite :=
  Proofs.Numeric.Approx.Formats.magnitude_le h

/-- This lattice is generally finer than the spacing of normal values. -/
theorem Contains.multiple (h : f.Contains q) : ∃ k : ℤ, q = k * f.quantum f.qmin :=
  Proofs.Numeric.Approx.Formats.multiple h

@[simp] theorem binary_maxFinite (f : BinFormat) : (binary f).maxFinite = f.maxFinite :=
  Proofs.Numeric.Approx.Formats.binary_maxFinite f

theorem decimal_contains {F : DecimalFormat} {q : ℚ} :
    (decimal F).Contains q ↔ ∃ n : Ieee754.Decimal.Number, F.Fits n ∧ n.value = |q| :=
  Proofs.Numeric.Approx.Formats.decimal_contains

end Floating

theorem Quantized.Contains.bounds {f : Quantized} {q : ℚ} (h : f.Contains q) :
    f.lower * f.step ≤ q ∧ q ≤ f.upper * f.step := by
  obtain ⟨k, hl, hu, rfl⟩ := h
  exact ⟨mul_le_mul_of_nonneg_right (Int.cast_le.mpr hl) f.step_pos.le,
    mul_le_mul_of_nonneg_right (Int.cast_le.mpr hu) f.step_pos.le⟩

/-! ## Observations and checked decoding -/

@[simp] theorem datum_fin (s : Bool) (m : ℚ) :
    toValue (Datum.fin s m) = Value.finite (Std.signed s m) := rfl
@[simp] theorem datum_negInf : toValue (Datum.inf true) = Value.negInf := rfl
@[simp] theorem datum_posInf : toValue (Datum.inf false) = Value.posInf := rfl
@[simp] theorem datum_nan (s : Bool) : toValue (Datum.nan s) = .nan := rfl

theorem datum_finite_iff (d : Datum) (r : ℝ) :
    toValue d = Value.finite r ↔ ∃ s m, d = .fin s m ∧ (Std.signed s m : ℝ) = r :=
  Proofs.Numeric.Approx.Formats.datum_finite_iff d r

theorem datum_orderedEq (a b : Datum) : OrderedEq a b ↔ a.compareValue b = some .eq :=
  Proofs.Numeric.Approx.Formats.datum_orderedEq a b

theorem datum_orderedLT (a b : Datum) : OrderedLT a b ↔ a.compareValue b = some .lt :=
  Proofs.Numeric.Approx.Formats.datum_orderedLT a b

@[simp] theorem binary_value {F : Interchange} (x : Binary F) : toValue x = toValue x.datum := rfl
@[simp] theorem decimal_value {F : DecimalFormat} (x : Ieee754.Decimal F) :
    toValue x = toValue x.datum := rfl
@[simp] theorem extended_value (x : Supported80) : toValue x = toValue x.raw.datum := rfl

theorem binary_equal {F : Interchange} (x y : Binary F) : OrderedEq x y ↔ x.equal y = true := by
  change OrderedEq x.datum y.datum ↔ _
  simp [datum_orderedEq, Binary.equal]

theorem f32_value (x : Binary32) : toValue (Binary32.equivF32 x) = toValue x := rfl
theorem f64_value (x : Binary64) : toValue (Binary64.equivF64 x) = toValue x := rfl

theorem f32_finite_iff (x : F32) (q : ℚ) : toValue x = Value.finite q ↔ x.toRat? = some q :=
  Proofs.Numeric.Approx.Formats.f32_finite_iff x q

theorem f64_finite_iff (x : F64) (q : ℚ) : toValue x = Value.finite q ↔ x.toRat? = some q :=
  Proofs.Numeric.Approx.Formats.f64_finite_iff x q

/-- Success preserves all 80 input bits, including any pseudo-denormal exponent. -/
theorem Supported80.ofRaw?_eq_some_iff (x : X87Extended80) (y : Supported80) :
    Supported80.ofRaw? x = some y ↔ x = y.raw :=
  Proofs.Numeric.Approx.Formats.ofRaw?_eq_some_iff x y

theorem Supported80.ofRaw?_eq_none_iff (x : X87Extended80) :
    Supported80.ofRaw? x = none ↔ x.classify = .unnormal ∨
      x.classify = .pseudoInfinity ∨ x.classify = .pseudoNaN :=
  Proofs.Numeric.Approx.Formats.ofRaw?_eq_none_iff x

theorem Supported80.isNaN_iff (x : Supported80) :
    IsNaN x ↔ x.raw.classify = .quietNaN ∨ x.raw.classify = .signalingNaN :=
  Proofs.Numeric.Approx.Formats.supported_isNaN x

instance (F : Interchange) : StandardNaN (Binary F) where
  nan := (Binary.deliver F .nearestTiesToEven (.nan false)).value
  isNaN_nan := by
    have h := (Binary.deliver_spec (F := F) .nearestTiesToEven (.nan false)).1
    rw [IsNaN, binary_value, h, datum_nan]

instance : StandardNaN F32 := ⟨Binary32.equivF32 nan, StandardNaN.isNaN_nan (α := Binary32)⟩
instance : StandardNaN F64 := ⟨Binary64.equivF64 nan, StandardNaN.isNaN_nan (α := Binary64)⟩
instance : StandardNaN Supported80 where
  nan := ⟨.indefinite, by decide +kernel⟩
  isNaN_nan := by
    have h : X87Extended80.indefinite.datum = .nan false := by decide +kernel
    rw [IsNaN, extended_value, h, datum_nan]

instance (F : DecimalFormat) : StandardNaN (Ieee754.Decimal F) :=
  ⟨.nan false false ⟨0, by cases F <;> decide⟩, rfl⟩

instance (F : FixedPoint.Format) : ExactView (FixedPoint.Number F) Dyadic :=
  ⟨FixedPoint.Number.toDyadic, FixedPoint.Number.toReal_toDyadic⟩
instance (F : FixedPoint.Format) : ExactView (FixedPoint.Number F) Numeric.Exact.Decimal :=
  ⟨fun x => Numeric.Exact.Dyadic.toDecimal x.toDyadic, FixedPoint.Number.toReal_toDyadic⟩

/-! ## Exact finite images -/

instance (F : Interchange) : LawfulFormat (Binary F) := Proofs.Numeric.Approx.Formats.binary_lawful F
instance : LawfulFormat F32 where
  contains x := LawfulFormat.contains (Binary32.equivF32.symm x)
  realizes q h := by
    obtain ⟨x, hx⟩ := LawfulFormat.realizes (α := Binary32) q h
    exact ⟨Binary32.equivF32 x, hx⟩
instance : LawfulFormat F64 where
  contains x := LawfulFormat.contains (Binary64.equivF64.symm x)
  realizes q h := by
    obtain ⟨x, hx⟩ := LawfulFormat.realizes (α := Binary64) q h
    exact ⟨Binary64.equivF64 x, hx⟩
instance : LawfulFormat Supported80 := Proofs.Numeric.Approx.Formats.extended_lawful
instance (F : DecimalFormat) : LawfulFormat (Ieee754.Decimal F) :=
  Proofs.Numeric.Approx.Formats.decimal_lawful F
instance (F : FixedPoint.Format) : LawfulFormat (FixedPoint.Number F) :=
  Proofs.Numeric.Approx.Formats.fixed_lawful F

theorem finite_image (α : Type*) [GeneralView α] [HasFormat α] [LawfulFormat α] (r : ℝ) :
    Representable α (Value.finite r) ↔ ∃ q : ℚ, r = (q : ℝ) ∧ (format α).Contains q := by
  constructor
  · rintro ⟨x, h⟩; exact LawfulFormat.contains x r h
  · rintro ⟨q, rfl, h⟩; exact LawfulFormat.realizes q h

theorem rational_image (α : Type*) [GeneralView α] [HasFormat α] [LawfulFormat α] (q : ℚ) :
    Representable α (Value.finite q) ↔ (format α).Contains q := by simp [finite_image]

/-! ## Conversion and rounding laws -/

/-- Transport the rational budget to the core's real observation. -/
theorem ErrorContract.real {ι α : Type*} [GeneralView α] {run : ι → Option α}
    {permitted : ι → Prop} {target budget : ι → ℚ} (h : ErrorContract run permitted target budget)
    {i : ι} (hi : permitted i) :
    ∃ y r, run i = some y ∧ toValue y = Value.finite r ∧ |r - (target i : ℝ)| ≤ (budget i : ℝ) := by
  obtain ⟨y, q, hy, hv, he⟩ := h i hi
  exact ⟨y, (q : ℝ), hy, hv, by exact_mod_cast he⟩

/-- A grid input is delivered exactly and raises no flags in any rounding direction. -/
theorem binary_exact {F : Interchange} (mode : RoundingMode) {q : ℚ}
    (h : (Floating.binary F.fmt).Contains q) :
    (Binary.ofRatWith (F := F) mode q).value.datum = .fin (decide (q < 0)) |q| ∧
      (Binary.ofRatWith (F := F) mode q).flags = {} :=
  Proofs.Numeric.Approx.Formats.binary_exact mode h

theorem decimal_exact {F : DecimalFormat} (mode : RoundingMode) {q : ℚ}
    (h : (Floating.decimal F).Contains q) :
    (Ieee754.Decimal.ofRatWith (F := F) mode q).value.datum = .fin (decide (q < 0)) |q| ∧
      (Ieee754.Decimal.ofRatWith (F := F) mode q).flags = {} :=
  Proofs.Numeric.Approx.Formats.decimal_exact mode h

/-- Nearest-even, gradual underflow, tininess after rounding, within finite range. -/
theorem binary_error (F : Interchange) :
    ErrorContract (fun q => some (Binary.ofRatWith (F := F) .nearestTiesToEven q).value)
      (fun q => |q| ≤ F.fmt.maxFinite) id (fun q => Precision.errorBound F.fmt |q|) :=
  Proofs.Numeric.Approx.Formats.binary_error F

/-- Value-level rounding, including x87 and its reduced precision settings. -/
theorem roundQ_error (f : BinFormat) (tin : TininessDetection) :
    ErrorContract (fun q => some (roundQ f tin .nearestTiesToEven (decide (q < 0)) |q|).1)
      (fun q => |q| ≤ f.maxFinite) id (fun q => Precision.errorBound f |q|) :=
  Proofs.Numeric.Approx.Formats.roundQ_error f tin

/-- Checked rescaling succeeds when the *rounded* coefficient fits. -/
theorem rescale_error (F G : FixedPoint.Format) (mode : RoundingMode)
    (hm : mode = .nearestTiesToEven ∨ mode = .nearestTiesToAway) :
    ErrorContract (fun x : FixedPoint.Number F => x.rescale? G mode)
      (fun x => G.storage.minValue ≤ G.roundedRaw mode x.toRat ∧
        G.roundedRaw mode x.toRat ≤ G.storage.maxValue)
      FixedPoint.Number.toRat (fun _ => G.step / 2) :=
  Proofs.Numeric.Approx.Formats.rescale_error F G mode hm

end Silmaril.Numeric.Approx.Formats
