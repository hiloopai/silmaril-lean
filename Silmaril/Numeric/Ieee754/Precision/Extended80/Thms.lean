module

public import Silmaril.Numeric.Exact.Thms
public import Silmaril.Numeric.Ieee754.Precision.Thms
public import Silmaril.Numeric.Ieee754.X87Extended80.Thms
import Silmaril.Proofs.Numeric.Ieee754.Precision.Extended80.Encoding

/-! # Full-precision x87 rounding in the two-word carrier

Use `Std.roundQ_spec` with `encode_roundSpec` or `nearest_error` for executable
rounding. These are value and storage theorems. They do not model x87 control
words, operand exceptions, traps, or NaN propagation.
-/

public section

namespace Silmaril.Numeric.Ieee754.Precision.Extended80

open Silmaril.Numeric.Ieee754.Std

/-- Includes pseudo-denormals under the hardware reading. -/
theorem datum_rep {a : X87Extended80} {s : Bool} {r : ℚ}
    (h : a.datum = .fin s r) :
    BinFormat.x87Extended.grid.Rep r ∧ r ≤ BinFormat.x87Extended.maxFinite :=
  Proofs.Numeric.Ieee754.Precision.Extended80.datum_rep h

/-- The exact signed value is a canonical dyadic. Only the carrier retains a zero sign. -/
theorem datum_dyadic {a : X87Extended80} {s : Bool} {r : ℚ}
    (h : a.datum = .fin s r) :
    let m : ℤ := a.significand.toNat
    let d := Silmaril.Numeric.Exact.Dyadic.ofScaled (if a.sign then -m else m)
      ((max a.exponent 1 : ℕ) - (16446 : ℤ))
    d.toRat = Std.signed s r :=
  Proofs.Numeric.Ieee754.Precision.Extended80.datum_dyadic h

/-- Standard encoding fits both fields, is canonical, and decodes without loss. -/
theorem encode_finite (s : Bool) {r : ℚ} (hr : BinFormat.x87Extended.grid.Rep r)
    (hm : r ≤ BinFormat.x87Extended.maxFinite) :
    let b := X87.encode (.fin s r)
    let a := X87Extended80.ofFields b
    a.fields = b ∧ a.canonical? = some a ∧ a.datum = .fin s r :=
  Proofs.Numeric.Ieee754.Precision.Extended80.encode_finite s hr hm

/-- Every specified numeric delivery survives packing, including directed
overflow to maximum finite and overflow to signed infinity. -/
theorem encode_roundSpec {x : ℚ} {s : Bool} {tin : TininessDetection} {mode : RoundingMode}
    {res : Datum} {fl : Flags} (h : RoundSpec .x87Extended tin mode s x res fl) :
    let b := X87.encode res
    let a := X87Extended80.ofFields b
    a.fields = b ∧ a.canonical? = some a ∧ a.datum = res :=
  Proofs.Numeric.Ieee754.Precision.Extended80.encode_roundSpec h

/-- In range, the packed result equals direct 64-bit-significand rounding.
`x87Extended_bound` gives relative error at most 2⁻⁶⁴ for normal magnitudes
and absolute error at most 2⁻¹⁶⁴⁴⁶ below the least normal. -/
theorem nearest_error {x : ℚ} {s : Bool} {tin : TininessDetection} {res : Datum} {fl : Flags}
    (hx : 0 ≤ x) (hm : x ≤ BinFormat.x87Extended.maxFinite)
    (h : RoundSpec .x87Extended tin .nearestTiesToEven s x res fl) :
    let a := X87Extended80.ofFields (X87.encode res)
    let r := nearest .x87Extended s x
    a.datum = .fin s r ∧ |r - x| ≤ errorBound .x87Extended x := by
  obtain ⟨hv, he⟩ := finite_error hx hm h
  exact ⟨(encode_roundSpec h).2.2.trans hv, he⟩

/-- Converting the stored mixed product to binary64 preserves the direct
result and flags. The exact intermediate has no flags. -/
theorem mul_via_storage {x y : ℚ}
    (hx : BinFormat.binary64.grid.Rep x) (hy : BinFormat.binary16.grid.Rep y)
    (hxm : x ≤ BinFormat.binary64.maxFinite) (hym : y ≤ BinFormat.binary16.maxFinite)
    (s t : Bool) (tin : TininessDetection) (first last : RoundingMode) :
    let e := exactMul (.fin s x) (.fin t y)
    let wide := deliverQ .x87Extended tin first e
    let a := X87Extended80.ofFields (X87.encode wide.1)
    a.datum = .fin (s ^^ t) (x * y) ∧ wide.2 = {} ∧
      deliverQ .binary64 tin last (exactConvert a.datum) = deliverQ .binary64 tin last e := by
  obtain ⟨he, hc⟩ := mul_via_x87Extended hx hy hxm hym s t tin first last
  have h := encode_roundSpec (roundQ_spec .x87Extended tin first (s ^^ t) (abs_nonneg (x * y)))
  exact ⟨h.2.2.trans (congrArg Prod.fst he), congrArg Prod.snd he,
    (congrArg (fun d => deliverQ .binary64 tin last (exactConvert d)) h.2.2).trans hc⟩

end Silmaril.Numeric.Ieee754.Precision.Extended80
