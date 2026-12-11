module

import Silmaril.Numeric.Ieee754.Decimal.Thms

/-! # Decimal representations, conversions and arithmetic, reduced in the kernel -/

open Silmaril.Numeric.Ieee754

set_option maxRecDepth 1000

-- Smallest positive subnormal, smallest normal and largest finite in each format.
example : (1e-101 : Decimal32) = .finite false ⟨1, -101⟩ (by decide) := by decide +kernel
example : (1.000000e-95 : Decimal32) = .finite false ⟨10^6, -101⟩ (by decide) := by decide +kernel
example : (9.999999e96 : Decimal32) =
    .finite false ⟨10^7 - 1, 90⟩ (by decide) := by decide +kernel

example : (1e-398 : Decimal64) = .finite false ⟨1, -398⟩ (by decide) := by decide +kernel
example : (1.000000000000000e-383 : Decimal64) =
    .finite false ⟨10^15, -398⟩ (by decide) := by decide +kernel
example : (9.999999999999999e384 : Decimal64) =
    .finite false ⟨10^16 - 1, 369⟩ (by decide) := by decide +kernel

example : (1e-6176 : Decimal128) = .finite false ⟨1, -6176⟩ (by decide) := by decide +kernel
example : (1.000000000000000000000000000000000e-6143 : Decimal128) =
    .finite false ⟨10^33, -6176⟩ (by decide) := by decide +kernel
example : (9.999999999999999999999999999999999e6144 : Decimal128) =
    .finite false ⟨10^34 - 1, 6111⟩ (by decide) := by decide +kernel

-- Strictly check the fields, even if another member of the cohort would fit.
example : (Decimal.ofNumber? false ⟨10^7, 0⟩ : Option Decimal32) = none := by decide +kernel
example : (Decimal.ofNumber? false ⟨10, -399⟩ : Option Decimal64) = none := by decide +kernel
example : (Decimal.ofNumber? false ⟨1, 6112⟩ : Option Decimal128) = none := by decide +kernel
example : (1e6112 : Decimal128) = .finite false ⟨10, 6111⟩ (by decide) := by decide +kernel
example : (-0e-500 : Decimal64) = .finite true ⟨0, -398⟩ (by decide) := by decide +kernel

-- Two distinct members of one cohort. Numeric equality also identifies both zero signs.
example : (1.00 : Decimal32) ≠ 1 ∧ (1.00 : Decimal32).equal 1 := by decide +kernel
example : (-0.00 : Decimal32) = .finite true ⟨0, -2⟩ (by decide) := by decide +kernel
example : (-0 : Decimal64) ≠ 0 ∧ (-0 : Decimal64).equal 0 := by decide +kernel
example : (-12.30 : Decimal64).toExact? = some (.ofScaled (-123) (-1)) := by decide +kernel
example : (Decimal.ofExact? (.ofScaled 1 (-1)) : Option Decimal32) =
    some 0.1000000 := by decide +kernel
example : (Decimal.ofRat? (1 / 3) : Option Decimal32) = none := by decide +kernel

private def snan : Decimal32 := .nan true true ⟨999999, by decide⟩
example : -snan = .nan false true ⟨999999, by decide⟩ ∧ !snan.equal snan := by decide +kernel
example : (Std.compareOp false snan.datum snan.datum).2.invalidOperation := by decide +kernel
example : snan.toExact? = none ∧ (Decimal.inf true : Decimal64).toExact? = none := by decide +kernel

-- Even and odd midpoints. The last input is strictly above the even midpoint.
example : (1.0000005 : Decimal32) = 1.000000 := by decide +kernel
example : (1.0000015 : Decimal32) = 1.000002 := by decide +kernel
example : (1.00000050000000001 : Decimal32) = 1.000001 := by decide +kernel
example : (1.00000050000000001 : Decimal64) = 1.000000500000000 := by decide +kernel
example : (1.0000000000000000000000000000000015 : Decimal128) =
    1.000000000000000000000000000000002 := by decide +kernel
example : (9.9999995 : Decimal32) = 10.00000 := by decide +kernel

example : (Decimal.ofRatWith .nearestTiesToAway 1.0000005 : Result Decimal32) =
    ⟨1.000001, { inexact := true }⟩ := by decide +kernel
example : (Decimal.ofRatWith .towardNegative (-1 / 3) : Result Decimal32) =
    ⟨-0.3333334, { inexact := true }⟩ := by decide +kernel
example : (Decimal.ofRatWith .towardPositive (-1 / 3) : Result Decimal32) =
    ⟨-0.3333333, { inexact := true }⟩ := by decide +kernel

-- Underflow requires inexactness. Tininess before rounding includes rounding up to normal.
example : (Decimal.ofNumberWith .nearestTiesToEven true ⟨5, -102⟩ : Result Decimal32) =
    ⟨-0e-101, { underflow := true, inexact := true }⟩ := by decide +kernel
example : (Decimal.ofNumberWith .nearestTiesToEven false ⟨10, -102⟩ : Result Decimal32) =
    .pure 1e-101 := by decide +kernel
example : (Decimal.ofNumberWith .nearestTiesToEven false ⟨9999995, -102⟩ : Result Decimal32) =
    ⟨1.000000e-95, { underflow := true, inexact := true }⟩ := by decide +kernel

-- Overflow is decided on the rounded unbounded grid, including a carry at the midpoint.
example : (Decimal.ofNumberWith .nearestTiesToEven false ⟨99999994, 89⟩ : Result Decimal32) =
    ⟨9.999999e96, { inexact := true }⟩ := by decide +kernel
example : (Decimal.ofNumberWith .nearestTiesToEven false ⟨99999995, 89⟩ : Result Decimal32) =
    ⟨.inf false, { overflow := true, inexact := true }⟩ := by decide +kernel
example : (Decimal.ofNumberWith .towardZero true ⟨1, 97⟩ : Result Decimal32) =
    ⟨-9.999999e96, { overflow := true, inexact := true }⟩ := by decide +kernel

example : (Decimal.ofNumberWith .towardNegative true ⟨1, -399⟩ : Result Decimal64) =
    ⟨-1e-398, { underflow := true, inexact := true }⟩ := by decide +kernel
example : (Decimal.ofNumberWith .towardPositive true ⟨1, 385⟩ : Result Decimal64) =
    ⟨-9.999999999999999e384, { overflow := true, inexact := true }⟩ := by decide +kernel
example : (Decimal.ofNumberWith .nearestTiesToAway false ⟨5, -6177⟩ : Result Decimal128) =
    ⟨1e-6176, { underflow := true, inexact := true }⟩ := by decide +kernel
example : (Decimal.ofNumberWith .towardNegative true ⟨1, 6145⟩ : Result Decimal128) =
    ⟨.inf true, { overflow := true, inexact := true }⟩ := by decide +kernel

-- The exponent sign and the operand sign are separate. Round the signed input directly.
example : (Decimal.ofScientificWith .towardNegative true 1 true 102 : Result Decimal32) =
    ⟨-1e-101, { inexact := true, underflow := true }⟩ := by decide +kernel
example : (Decimal.ofScientificWith .towardPositive true 1 true 102 : Result Decimal32) =
    ⟨-0e-101, { inexact := true, underflow := true }⟩ := by decide +kernel
example : (Decimal.ofScientificWith .towardPositive true 0 false 120 : Result Decimal32) =
    .pure (-0e90) := by decide +kernel

-- The public theorem applies even at a midpoint below the least positive subnormal.
example : ∃ r, (-5e-102 : Decimal32).datum = .fin true r ∧ 0 ≤ r ∧
    |-r - -(5 * 10 ^ (-102 : Int))| ≤ Decimal.power (-101) / 2 := by
  rw [← show Decimal.qexp .decimal32 (5 * 10 ^ (-102 : Int)) = -101 by decide +kernel]
  exact Decimal.neg_ofScientific_error (F := .decimal32) 5 true 102 (by decide +kernel)

/-! ## Arithmetic, including structural equality of cohort members -/

open Decimal

example : (1.20 : Decimal32) + 3 = 4.20 := by decide +kernel
example : (1.2 : Decimal64) - 1.200 = 0.000 := by decide +kernel
example : (1.20 : Decimal128) * 3.0 = 3.600 := by decide +kernel
example : (2.400 : Decimal32) / 2.0 = 1.20 := by decide +kernel
example : (1 : Decimal32) / 8 = 0.125 := by decide +kernel
example : addWith .nearestTiesToEven (9999999 : Decimal32) 1 =
    .pure 1.000000e7 := by decide +kernel
example : mulWith .nearestTiesToEven (1e90 : Decimal32) 1e2 =
    .pure 100e90 := by decide +kernel
example : divWith .towardNegative (-1 : Decimal32) 3 =
    ⟨-0.3333334, { inexact := true }⟩ := by decide +kernel
example : divWith .towardPositive (-1 : Decimal32) 3 =
    ⟨-0.3333333, { inexact := true }⟩ := by decide +kernel
example : addWith .nearestTiesToAway (1 : Decimal32) 5e-7 =
    ⟨1.000001, { inexact := true }⟩ := by decide +kernel

-- The rounded product would erase the residual or overflow before cancellation.
example : fmaWith .nearestTiesToEven (1.000001 : Decimal32) 0.999999 (-1) =
    .pure (-1e-12) := by decide +kernel
example : (1.000001 : Decimal32) * 0.999999 - 1 = 0.000000 := by decide +kernel
example : fmaWith .towardZero (9.999999e96 : Decimal32) 2 (-9.999999e96) =
    .pure 9.999999e96 := by decide +kernel
example : fma (1.20 : Decimal32) 3.0 2 = 5.600 := by decide +kernel

-- Direction-dependent cancellation, same-sign zeros, clamped zero and exact subnormal.
example : subWith .towardNegative (1.0 : Decimal32) 1.00 = .pure (-0.00) := by decide +kernel
example : (-0.0 : Decimal32) + (-0.00) = -0.00 := by decide +kernel
example : (-0e-398 : Decimal64) * 0.01 = -0e-398 := by decide +kernel
example : mulWith .towardZero (1e-100 : Decimal32) 0.1 = .pure 1e-101 := by decide +kernel
example : divWith .nearestTiesToEven (-1e-101 : Decimal32) 2 =
    ⟨-0e-101, { underflow := true, inexact := true }⟩ := by decide +kernel
example : divWith .nearestTiesToEven (1999999e-101 : Decimal32) 2 =
    ⟨1.000000e-95, { underflow := true, inexact := true }⟩ := by decide +kernel
example : mulWith .towardZero (-9.999999e96 : Decimal32) 2 =
    ⟨-9.999999e96, { overflow := true, inexact := true }⟩ := by decide +kernel

private def pinf : Decimal32 := .inf false
private def qnan : Decimal32 := .nan true false ⟨17, by decide⟩
private def invalid : Result Decimal32 := ⟨canonicalNaN _, { invalidOperation := true }⟩

example : addWith .towardZero pinf (-pinf) = invalid := by decide +kernel
example : mulWith .towardZero pinf 0 = invalid := by decide +kernel
example : divWith .towardZero (0 : Decimal32) 0 = invalid := by decide +kernel
example : divWith .towardZero pinf pinf = invalid := by decide +kernel
example : divWith .towardZero pinf (-0) = .pure (-pinf) := by decide +kernel
example : divWith .towardZero (1 : Decimal32) (-0) =
    ⟨-pinf, { divisionByZero := true }⟩ := by decide +kernel
example : divWith .towardZero (-1) pinf = .pure (-0e-101) := by decide +kernel
example : negate snan = .pure (.nan false true ⟨999999, by decide⟩) := by decide +kernel
example : subWith .towardZero 1 snan =
    ⟨.nan true false ⟨999999, by decide⟩, { invalidOperation := true }⟩ := by decide +kernel
example : addWith .towardZero qnan snan = ⟨qnan, { invalidOperation := true }⟩ := by decide +kernel
example : mulWith .towardZero snan 1 { nan := .canonical } = invalid := by decide +kernel
example : fmaWith .towardZero pinf 0 qnan = ⟨qnan, { invalidOperation := true }⟩ := by decide +kernel
example : fmaWith .towardZero pinf 0 qnan { infZeroQNaN := false } = .pure qnan := by decide +kernel

-- IEEE remainder uses a nearest-even quotient of unbounded precision.
example : remainder (7.0 : Decimal32) 2 = -1.0 := by decide +kernel
example : remainder (5 : Decimal64) (-2.00) = 1.00 := by decide +kernel
example : remainderWith (-12.0 : Decimal32) 3.00 = .pure (-0.00) := by decide +kernel
example : remainderWith (1e90 : Decimal32) 3e-101 = .pure 1e-101 := by decide +kernel
example : remainderWith (-1e3) pinf = .pure (-1e3) := by decide +kernel
example : remainderWith pinf 2 = invalid := by decide +kernel
example : remainderWith (1 : Decimal32) 0 = invalid := by decide +kernel
example : remainderWith 1 snan { nan := .canonical } = invalid := by decide +kernel

example : roundToIntegral (2.5 : Decimal128) = 2 := by decide +kernel
example : roundToIntegralWith .nearestTiesToAway true (-2.50 : Decimal32) =
    ⟨-3, { inexact := true }⟩ := by decide +kernel
example : roundToIntegralWith .towardPositive false (-1e-101 : Decimal32) =
    .pure (-0) := by decide +kernel
example : roundToIntegralWith .towardNegative true (-0.1 : Decimal32) =
    ⟨-1, { inexact := true }⟩ := by decide +kernel
example : roundToIntegralWith .towardZero true (10.00 : Decimal32) = .pure 10 := by decide +kernel
example : roundToIntegralWith .towardZero true (-10e5 : Decimal32) = .pure (-10e5) := by decide +kernel
example : roundToIntegralWith .towardZero true (-pinf) = .pure (-pinf) := by decide +kernel
example : roundToIntegralWith .towardZero false snan { nan := .canonical } =
    invalid := by decide +kernel

-- Square root selects the nearest cohort at floor(exponent / 2) on exact results.
example : sqrt (4.0 : Decimal32) = 2.0 := by decide +kernel
example : sqrt (0.0400 : Decimal64) = 0.20 := by decide +kernel
example : sqrt (144 : Decimal128) = 12 := by decide +kernel
example : sqrtWith .towardNegative (-0e-101 : Decimal32) = .pure (-0e-51) := by decide +kernel
example : sqrtWith .nearestTiesToEven (2 : Decimal32) =
    ⟨1.414214, { inexact := true }⟩ := by decide +kernel
example : sqrtWith .towardZero (2 : Decimal32) =
    ⟨1.414213, { inexact := true }⟩ := by decide +kernel
example : sqrtWith .towardPositive (99.99999 : Decimal32) =
    ⟨10.00000, { inexact := true }⟩ := by decide +kernel
example : sqrtWith .nearestTiesToAway (1e-101 : Decimal32) =
    ⟨3.162278e-51, { inexact := true }⟩ := by decide +kernel
example : sqrtWith .towardPositive (9.999999e96 : Decimal32) =
    ⟨3.162278e48, { inexact := true }⟩ := by decide +kernel
example : sqrtWith .towardZero (-1 : Decimal32) = invalid := by decide +kernel
example : sqrtWith .towardZero (-pinf) = invalid := by decide +kernel
example : sqrtWith .towardZero pinf = .pure pinf := by decide +kernel
example : sqrtWith .towardZero qnan = .pure qnan := by decide +kernel
example : sqrtWith .towardZero snan { nan := .canonical } = invalid := by decide +kernel

-- Quantize uses only the target's exponent and never raises underflow or overflow.
example : sameQuantum (1.00 : Decimal32) (-0.00) ∧ !sameQuantum (1.00 : Decimal32) 1 :=
  by decide +kernel
example : sameQuantum snan qnan ∧ sameQuantum pinf (-pinf) ∧ !sameQuantum snan pinf :=
  by decide +kernel
example : quantize (2.17 : Decimal64) (-0.123) = 2.170 := by decide +kernel
example : quantizeWith .nearestTiesToEven (-1.25 : Decimal32) 0.1 =
    ⟨-1.2, { inexact := true }⟩ := by decide +kernel
example : quantizeWith .nearestTiesToAway (-1.25 : Decimal32) 0.1 =
    ⟨-1.3, { inexact := true }⟩ := by decide +kernel
example : quantizeWith .towardPositive (-1e-101 : Decimal32) 0e-100 =
    ⟨-0e-100, { inexact := true }⟩ := by decide +kernel
example : quantizeWith .towardNegative (-1e-101 : Decimal32) 0e-100 =
    ⟨-1e-100, { inexact := true }⟩ := by decide +kernel
example : quantizeWith .towardZero (9999999 : Decimal32) 0.0 = invalid := by decide +kernel
example : quantizeWith .towardZero (-pinf) pinf = .pure (-pinf) := by decide +kernel
example : quantizeWith .towardZero pinf 0 = invalid := by decide +kernel
example : quantizeWith .towardZero 1 pinf = invalid := by decide +kernel
example : quantizeWith .towardZero pinf qnan = .pure qnan := by decide +kernel
example : quantizeWith .towardZero qnan snan = ⟨qnan, { invalidOperation := true }⟩ :=
  by decide +kernel

-- Scale the exact value, including when a bounded power of ten would overflow.
example : scaleB (-1.20 : Decimal128) 1 = -12.0 := by decide +kernel
example : scaleBWith .towardZero (1e-101 : Decimal32) 191 = .pure 1e90 := by decide +kernel
example : scaleBWith .towardZero (1e90 : Decimal32) 1 = .pure 10e90 := by decide +kernel
example : scaleBWith .towardZero (-0.00 : Decimal32) 99 = .pure (-0e90) := by decide +kernel
example : scaleBWith .towardPositive (1e90 : Decimal32) 7 =
    ⟨pinf, { overflow := true, inexact := true }⟩ := by decide +kernel
example : scaleBWith .towardZero (-1e-101 : Decimal32) (-1) =
    ⟨-0e-101, { underflow := true, inexact := true }⟩ := by decide +kernel
example : scaleBWith .towardNegative (-pinf) 3 = .pure (-pinf) := by decide +kernel
example : scaleBWith .towardZero snan 0 { nan := .canonical } = invalid := by decide +kernel
