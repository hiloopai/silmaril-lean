module

public import Silmaril.Numeric.Approx.Constants.Defs
public import Silmaril.Numeric.Approx.Ball.Thms
public import Silmaril.Numeric.Approx.Formats.Thms
import Silmaril.Proofs.Numeric.Approx.Constants.Binary
import Silmaril.Proofs.Numeric.Approx.Constants.Decimal
import Silmaril.Proofs.Numeric.Approx.Constants.Distance
import Silmaril.Proofs.Numeric.Approx.Constants.Enclosures
import Silmaril.Proofs.Numeric.Approx.Constants.Fixed
import Silmaril.Proofs.Numeric.Approx.Constants.Formats

/-! # Rounding and represented-value error of real constants -/

public section

namespace Silmaril.Numeric.Approx.Constants

open Ieee754 Ieee754.Std

variable {i : Interval} {x : ℝ} {r s : ℚ} {f : BinFormat}

theorem Constant.contains (c : Constant) : c.bounds.Contains c.real :=
  Proofs.Numeric.Approx.Constants.contains c

theorem Interval.error_lt (hx : i.Contains x) (r : ℚ) : |(r : ℝ) - x| < (i.error r : ℝ) :=
  Proofs.Numeric.Approx.Constants.error hx r

theorem Constant.mem_ball (c : Constant) (r : ℚ) : Value.finite c.real ∈ enclose (c.ball r) := by
  rw [Ball.mem_enclose_real, abs_sub_comm]
  exact (Interval.error_lt c.contains r).le

/-- Weak endpoint optimality implies strict interior optimality against each distinct value. -/
theorem Interval.closer (hx : i.Contains x) (hl : |r - i.lo| ≤ |s - i.lo|)
    (hu : |r - i.hi| ≤ |s - i.hi|) : CloserIfDistinct x r s :=
  Proofs.Numeric.Approx.Constants.closer hx hl hu

theorem NearestValue.le {α : Type*} [GeneralView α] {a : α} (h : NearestValue x a r)
    {y : ℝ} (hy : Representable α (Value.finite y)) : |(r : ℝ) - x| ≤ |y - x| := by
  by_cases he : y = (r : ℝ)
  · rw [he]
  · exact (h.best y hy he).le

theorem NearestValue.map {α β : Type*} [GeneralView α] [GeneralView β] {a : α}
    (h : NearestValue x a r) (e : α ≃ β) (view : ∀ b, toValue (e b) = toValue b) :
    NearestValue x (e a) r :=
  Proofs.Numeric.Approx.Constants.nearest_map h e view

/-! ## Arbitrary open enclosures -/

theorem Interval.grid_rounded (hx : i.Contains x) (h : i.BinaryOK f) :
    f.grid.RoundMag .nearestTiesToEven false x (i.magnitude f : ℝ) :=
  Proofs.Numeric.Approx.Constants.grid_rounded hx h

theorem Interval.grid_best (hx : i.Contains x) (h : i.BinaryOK f)
    (sign : Bool) {q : ℚ} (hq : f.grid.Rep q) :
    CloserIfDistinct x (i.magnitude f) (Std.signed sign q) :=
  Proofs.Numeric.Approx.Constants.grid_best hx h sign hq

theorem Interval.binary_spec (hx : i.Contains x) {F : Interchange} {a : Binary F}
    (ha : i.binary? F = some a) : BinaryCorrect i x a :=
  Proofs.Numeric.Approx.Constants.binary_spec hx ha

theorem Interval.fixed?_eq_some_iff (F : FixedPoint.Format) (a : FixedPoint.Number F) :
    i.fixed? F = some a ↔ i.lo < i.hi ∧
      F.roundedRaw .nearestTiesToEven i.lo = a.raw ∧ F.roundedRaw .nearestTiesToEven i.hi = a.raw := by
  simp only [Interval.fixed?]
  grind [FixedPoint.Number.ofRaw?_eq_some_iff]

/-- Range is checked after rounding and before narrowing. -/
theorem Interval.fixed?_isSome (F : FixedPoint.Format) :
    let n := F.roundedRaw .nearestTiesToEven i.lo
    (i.fixed? F).isSome ↔ i.lo < i.hi ∧ n = F.roundedRaw .nearestTiesToEven i.hi ∧
      F.storage.minValue ≤ n ∧ n ≤ F.storage.maxValue := by
  simp only [Interval.fixed?, Option.isSome_iff_ne_none]
  grind [FixedPoint.Number.ofRaw?_eq_none_iff]

theorem Interval.fixed_spec (hx : i.Contains x) {F : FixedPoint.Format} {a : FixedPoint.Number F}
    (ha : i.fixed? F = some a) : FixedCorrect x a :=
  Proofs.Numeric.Approx.Constants.fixed_spec hx ha

theorem Interval.decimal_spec (hx : i.Contains x) (h0 : 0 ≤ i.lo) {F : DecimalFormat}
    (hl : (Decimal.roundWith F .nearestTiesToEven false i.lo).value.datum = .fin false r)
    (hu : (Decimal.roundWith F .nearestTiesToEven false i.hi).value.datum = .fin false r) :
    DecimalCorrect i x (Decimal.roundWith F .nearestTiesToEven false i.lo).value r :=
  Proofs.Numeric.Approx.Constants.decimal_spec hx h0 hl hu

/-! ## Guaranteed formats -/

namespace Constant

variable (c : Constant)

theorem binade_bounds : (2 : ℝ) ^ c.binade < c.real ∧ c.real < (2 : ℝ) ^ (c.binade + 1) :=
  Proofs.Numeric.Approx.Constants.binade_bounds c c.contains

theorem binaryOK (hf : f ∈ binaryFormats) : c.bounds.BinaryOK f :=
  (Proofs.Numeric.Approx.Constants.binary_bounds c hf).1

/-- Half a unit in the last place in the target's binade. -/
theorem binary_error (hf : f ∈ binaryFormats) :
    |(c.bounds.magnitude f : ℝ) - c.real| < (2 : ℝ) ^ (c.binade - (f.prec : ℤ)) := by
  refine (Interval.error_lt c.contains _).trans_le ?_
  simpa using (Rat.cast_le (K := ℝ)).mpr (Proofs.Numeric.Approx.Constants.binary_bounds c hf).2

theorem midpoint_error : |(c.bounds.midpoint : ℝ) - c.real| < 1 / 10 ^ 38 := by
  have h : c.bounds.error c.bounds.midpoint ≤ 1 / 10 ^ 38 := by cases c <;> decide +kernel
  exact (Interval.error_lt c.contains _).trans_le (by simpa using (Rat.cast_le (K := ℝ)).mpr h)

theorem binary_spec {F : Interchange} (h : c.bounds.BinaryOK F.fmt) :
    BinaryCorrect c.bounds c.real (Binary.ofRatWith (F := F) .nearestTiesToEven c.bounds.lo).value :=
  Interval.binary_spec c.contains (by simp [Interval.binary?, h])

theorem binary32_spec : BinaryCorrect c.bounds c.real c.binary32 :=
  c.binary_spec (c.binaryOK (f := .binary32) (by simp [binaryFormats]))

theorem binary64_spec : BinaryCorrect c.bounds c.real c.binary64 :=
  c.binary_spec (c.binaryOK (f := .binary64) (by simp [binaryFormats]))

theorem f32_spec : NearestValue c.real c.f32 (c.bounds.magnitude .binary32) :=
  c.binary32_spec.nearest.map Binary32.equivF32 Formats.f32_value

theorem f64_spec : NearestValue c.real c.f64 (c.bounds.magnitude .binary64) :=
  c.binary64_spec.nearest.map Binary64.equivF64 Formats.f64_value

theorem extended80_decoded :
    c.extended80.datum = .fin false (c.bounds.magnitude .x87Extended) ∧
    c.extended80.canonical? = some c.extended80 :=
  Proofs.Numeric.Approx.Constants.extended80_decoded c

theorem supported80_spec : NearestValue c.real c.supported80 (c.bounds.magnitude .x87Extended) :=
  Proofs.Numeric.Approx.Constants.nearest_of_datum (fun a => a.raw.datum) Formats.extended_value
    c.extended80_decoded.1 (fun _ s _ h => Interval.grid_best c.contains
      (c.binaryOK (by simp [binaryFormats])) s (Proofs.Numeric.Approx.Constants.extended80_rep h))

theorem decimal_spec (F : DecimalFormat) :
    ∃ r, DecimalCorrect c.bounds c.real (c.decimal F) r ∧
      |(r : ℝ) - c.real| < 1 / (2 * (10 : ℝ) ^ (F.prec - 1)) :=
  Proofs.Numeric.Approx.Constants.constant_decimal c F c.contains
    (by cases c <;> decide +kernel)

end Constant

end Silmaril.Numeric.Approx.Constants
