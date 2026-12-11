module

import Silmaril.Numeric.Exact.Defs
import Silmaril.Numeric.Ieee754.Defs

/-! # Binary128 boundaries and failures of nearest-even double rounding -/

namespace Silmaril.Numeric.Ieee754.Precision

open Silmaril.Numeric.Ieee754.Std

private def quad (n e : ℤ) : Fields × Flags :=
  let x := (Silmaril.Numeric.Exact.Dyadic.ofScaled n e).toRat
  let r : Result Binary128 := Binary.ofRatWith .nearestTiesToEven x
  (r.value.fields, r.flags)

-- Least subnormal, and the midpoint between it and zero.
private theorem leastSubnormal : quad 1 (-16494) = (⟨false, 0, 1⟩, {}) := by decide +kernel
private theorem tieToZero : quad 1 (-16495) = (⟨false, 0, 0⟩, { underflow := true, inexact := true }) :=
  by decide +kernel

-- The midpoint below the least normal is tiny at unbounded exponent range,
-- even though gradual rounding chooses the least normal.
private theorem tieToNormal : quad (2 ^ 113 - 1) (-16495) =
    (⟨false, 1, 0⟩, { underflow := true, inexact := true }) := by decide +kernel

-- Both parities near 1.
private theorem evenDown : quad (2 ^ 113 + 1) (-113) =
    (⟨false, 16383, 0⟩, { inexact := true }) := by decide +kernel
private theorem evenUp : quad (2 ^ 113 + 3) (-113) =
    (⟨false, 16383, 2⟩, { inexact := true }) := by decide +kernel

-- Maximum finite and the midpoint to the next unbounded grid value.
private theorem largestFinite : quad (2 ^ 113 - 1) 16271 =
    (⟨false, 32766, 2 ^ 112 - 1⟩, {}) := by decide +kernel
private theorem tieToInfinity : quad (2 ^ 114 - 1) 16270 =
    (⟨false, 32767, 0⟩, { overflow := true, inexact := true }) := by decide +kernel

-- A signed terminating decimal with a nonterminating binary expansion.
private theorem negativeTenth :
    (Binary.ofRatWith .nearestTiesToEven
      (Silmaril.Numeric.Exact.Decimal.ofScaled (-1) (-1)).toRat : Result Binary128) =
    ⟨⟨0xBFFB999999999999999999999999999A#_⟩, { inexact := true }⟩ := by decide +kernel

private def rn (f : BinFormat) (e : Std.Exact ℚ) : Datum :=
  (deliverQ f .afterRounding .nearestTiesToEven e).1

-- All inputs below are decoded finite binary64 encodings.
private def b64 := Interchange.binary64.decode

-- 1 + (2^-53 + 2^-65). x87 lands on the midpoint above 1.
private def sum := exactAdd .nearestTiesToEven
  (b64 ⟨false, 1023, 0⟩) (b64 ⟨false, 970, 2 ^ 40⟩)

private theorem x87_sum : rn .x87Extended sum = .fin false (1 + 2 ^ (-53 : ℤ)) ∧
    rn .binary64 (exactConvert (rn .x87Extended sum)) = .fin false 1 ∧
    rn .binary64 sum = .fin false (1 + 2 ^ (-52 : ℤ)) := by decide +kernel

-- (1 + 2^-27)(1 - 2^-27) - 2^-115. Binary128 lands on the midpoint below 1.
private def fused := exactFma false .nearestTiesToEven
  (b64 ⟨false, 1023, 2 ^ 25⟩) (b64 ⟨false, 1022, 2 ^ 52 - 2 ^ 26⟩) (b64 ⟨true, 908, 0⟩)

private theorem binary128_fma : rn .binary128 fused = .fin false (1 - 2 ^ (-54 : ℤ)) ∧
    rn .binary64 (exactConvert (rn .binary128 fused)) = .fin false 1 ∧
    rn .binary64 fused = .fin false (1 - 2 ^ (-53 : ℤ)) := by decide +kernel

end Silmaril.Numeric.Ieee754.Precision
