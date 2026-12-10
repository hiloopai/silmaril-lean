module

public import Silmaril.Numeric.Ieee754.Thms
public import Silmaril.Numeric.Ieee754.Std.IntegerRound
import Silmaril.Proofs.Numeric.Ieee754.Integral

/-! # Exact delivery of same-format integral operations -/

public section

namespace Silmaril.Numeric.Ieee754.Binary

/-- All six named formats satisfy the exponent guard. Finite inputs retain
their sign and the rounded integer fits exactly. Only the Exact variant can
signal inexact, precisely when the magnitude changes. -/
theorem roundToIntegralWith_fin {F : Std.Interchange} (mode : RoundingMode) (exact : Bool)
    (he : F.fmt.prec ≤ F.fmt.emax) {x : Binary F} {s : Bool} {m : ℚ} (hx : x.datum = .fin s m) :
    let n := Std.roundIntMag mode s m
    let r := roundToIntegralWith mode exact x
    r.value.datum = .fin s n ∧ r.flags = { inexact := exact && decide ((n : ℚ) ≠ m) } :=
  Proofs.Numeric.Ieee754.Integral.roundToIntegralWith_fin mode exact he hx

/-- With a finite dividend and finite nonzero divisor the exact IEEE remainder
fits without rounding or flags, including subnormal results. Its magnitude is
at most half the divisor's. An exact zero has the dividend's sign. -/
theorem remainder_fin {F : Std.Interchange} {x y : Binary F} {a b : Bool} {m n : ℚ}
    (hx : x.datum = .fin a m) (hy : y.datum = .fin b n) (hn : n ≠ 0) :
    ∃ s r, Std.exactRem x.datum y.datum = .num s r ∧
      (remainder x y).datum = .fin s r ∧ (remainderResult x y).flags = {} ∧
      (r = 0 → s = a) ∧ r ≤ n / 2 :=
  Proofs.Numeric.Ieee754.Integral.remainder_fin hx hy hn

end Silmaril.Numeric.Ieee754.Binary
