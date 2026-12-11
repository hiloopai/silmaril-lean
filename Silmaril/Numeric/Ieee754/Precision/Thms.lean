module

public import Silmaril.Numeric.Ieee754.Precision.Defs
public import Silmaril.Numeric.Ieee754.Std.Ops
import Silmaril.Proofs.Numeric.Ieee754.Precision.Error
import Silmaril.Proofs.Numeric.Ieee754.Precision.Product

/-! # Absolute and relative nearest-even error, and comparisons across precisions -/

public section

namespace Silmaril.Numeric.Ieee754.Precision

open Silmaril.Numeric.Ieee754.Std

variable {f : BinFormat} {neg : Bool} {x r c : ℚ}

/-- Compare with any candidate on the same grid, independently of how it was computed. -/
theorem nearest_le {g : Grid} (hr : g.RoundMag .nearestTiesToEven neg x r) (hc : g.Rep c) :
    |r - x| ≤ |c - x| :=
  Proofs.Numeric.Ieee754.Precision.nearest_le hr hc

/-- Half a quantum at the exact magnitude, including clamping and binade boundaries. -/
theorem half_quantum (hx : 0 < x) (hr : f.grid.RoundMag .nearestTiesToEven neg x r) :
    |r - x| ≤ (2 : ℚ) ^ (f.grid.qexp x - 1) :=
  Proofs.Numeric.Ieee754.Precision.half_quantum hx hr

/-- Relative error at most `2^(-p)`, in division-free form. -/
theorem normal_error (hx : (2 : ℚ) ^ f.emin ≤ x)
    (hr : f.grid.RoundMag .nearestTiesToEven neg x r) :
    |r - x| ≤ x * (2 : ℚ) ^ (-(f.prec : ℤ)) :=
  Proofs.Numeric.Ieee754.Precision.normal_error hx hr

/-- Absolute error at most half the least subnormal, even when rounding to zero or up
to the least normal. -/
theorem subnormal_error (hx : 0 ≤ x) (ht : x < (2 : ℚ) ^ f.emin)
    (hr : f.grid.RoundMag .nearestTiesToEven neg x r) :
    |r - x| ≤ (2 : ℚ) ^ (f.emin - (f.prec : ℤ)) :=
  Proofs.Numeric.Ieee754.Precision.subnormal_error hx ht hr

/-- Every specified delivery in the finite range agrees with pure grid rounding.
This applies to `roundQ` via `roundQ_spec` for either tininess policy. -/
theorem finite_error {tin : TininessDetection} {res : Datum} {fl : Flags}
    (hx : 0 ≤ x) (hm : x ≤ f.maxFinite)
    (hs : RoundSpec f tin .nearestTiesToEven neg x res fl) :
    res = .fin neg (nearest f neg x) ∧ |nearest f neg x - x| ≤ errorBound f x :=
  Proofs.Numeric.Ieee754.Precision.finite_error hx hm hs

theorem signed_error (neg : Bool) (x r : ℚ) :
    |signed neg r - signed neg x| = |r - x| := by
  cases neg <;> simp [signed, neg_add_eq_sub, abs_sub_comm]

theorem binary64_bound (x : ℚ) : errorBound .binary64 x =
    if x < 2 ^ (-1022 : ℤ) then 2 ^ (-1075 : ℤ) else x * 2 ^ (-53 : ℤ) := rfl

theorem x87Extended_bound (x : ℚ) : errorBound .x87Extended x =
    if x < 2 ^ (-16382 : ℤ) then 2 ^ (-16446 : ℤ) else x * 2 ^ (-64 : ℤ) := rfl

theorem binary128_bound (x : ℚ) : errorBound .binary128 x =
    if x < 2 ^ (-16382 : ℤ) then 2 ^ (-16495 : ℤ) else x * 2 ^ (-113 : ℤ) := rfl

/-- Direct grid rounding improves or preserves the actual distance on nested grids.
Use `finite_error` for the delivered data in their common finite range. -/
theorem wider_le {w : BinFormat} (hp : f.prec ≤ w.prec) (hq : w.qmin ≤ f.qmin)
    (hx : 0 ≤ x) : |nearest w neg x - x| ≤ |nearest f neg x - x| :=
  Proofs.Numeric.Ieee754.Precision.wider_le hp hq hx

theorem errors_ordered (hx : 0 ≤ x) :
    |nearest .binary128 neg x - x| ≤ |nearest .x87Extended neg x - x| ∧
    |nearest .x87Extended neg x - x| ≤ |nearest .binary64 neg x - x| :=
  ⟨wider_le (by decide) (by decide) hx, wider_le (by decide) (by decide) hx⟩

/-- Rounding an approximation `y` back to the target grid cannot beat direct
nearest rounding of `x` in absolute distance. -/
theorem direct_le (hx : 0 ≤ x) {y : ℚ} (hy : 0 ≤ y) :
    |nearest f neg x - x| ≤ |nearest f neg y - x| :=
  nearest_le (f.grid.roundMagQ_spec f.one_le_prec .nearestTiesToEven neg hx)
    (f.grid.roundMagQ_spec f.one_le_prec .nearestTiesToEven neg hy).rep

/-! ## Exact intermediates for multiplication followed by binary64 conversion -/

/-- Representable finite magnitudes are unchanged, with no flags in any rounding mode. -/
theorem roundQ_exact (hr : f.grid.Rep x) (hm : x ≤ f.maxFinite)
    (tin : TininessDetection) (mode : RoundingMode) (neg : Bool) :
    roundQ f tin mode neg x = (.fin neg x, {}) :=
  Proofs.Numeric.Ieee754.Precision.roundQ_exact hr hm tin mode neg

/-- The significand widths add, as do the least quantum exponents.
Overflow is a separate range check. -/
theorem product_rep {a b w : BinFormat} (hp : a.prec + b.prec ≤ w.prec)
    (hq : w.qmin ≤ a.qmin + b.qmin) {x y : ℚ} (hx : a.grid.Rep x) (hy : b.grid.Rep y) :
    w.grid.Rep (x * y) :=
  Proofs.Numeric.Ieee754.Precision.product_rep hp hq hx hy

/-- All finite binary64 products, including subnormal operands and signed zeros. -/
theorem mul_via_binary128 {x y : ℚ}
    (hx : BinFormat.binary64.grid.Rep x) (hy : BinFormat.binary64.grid.Rep y)
    (hxm : x ≤ BinFormat.binary64.maxFinite) (hym : y ≤ BinFormat.binary64.maxFinite)
    (s t : Bool) (tin : TininessDetection) (first last : RoundingMode) :
    let e := exactMul (.fin s x) (.fin t y)
    let wide := deliverQ .binary128 tin first e
    wide = (.fin (s ^^ t) (x * y), {}) ∧
      deliverQ .binary64 tin last (exactConvert wide.1) = deliverQ .binary64 tin last e :=
  Proofs.Numeric.Ieee754.Precision.mul_via (w := .binary128) (by decide) (by decide)
    (by decide +kernel) hx hy hxm hym s t tin first last

/-- Mixed products with a finite binary16 operand fit the 64-bit x87 significand. -/
theorem mul_via_x87Extended {x y : ℚ}
    (hx : BinFormat.binary64.grid.Rep x) (hy : BinFormat.binary16.grid.Rep y)
    (hxm : x ≤ BinFormat.binary64.maxFinite) (hym : y ≤ BinFormat.binary16.maxFinite)
    (s t : Bool) (tin : TininessDetection) (first last : RoundingMode) :
    let e := exactMul (.fin s x) (.fin t y)
    let wide := deliverQ .x87Extended tin first e
    wide = (.fin (s ^^ t) (x * y), {}) ∧
      deliverQ .binary64 tin last (exactConvert wide.1) = deliverQ .binary64 tin last e :=
  Proofs.Numeric.Ieee754.Precision.mul_via (w := .x87Extended) (by decide) (by decide)
    (by decide +kernel) hx hy hxm hym s t tin first last

end Silmaril.Numeric.Ieee754.Precision
