module

import Silmaril.Numeric.Ieee754.Thms
import Silmaril.Numeric.Ieee754.Integral.Thms

/-! # Binary literals and arithmetic, reduced in the kernel -/

open Silmaril.Numeric.Ieee754

set_option maxHeartbeats 200000
set_option maxRecDepth 1000

-- Both exponent signs, including a decimal fraction that is inexact in binary.
example : (1.25e3 : Binary16).bits = 0x64E2#_ := by decide +kernel
example : (1e-1 : Binary32).bits = 0x3DCCCCCD#_ := by decide +kernel
example : (-0.1 : Binary64).bits = 0xBFB999999999999A#_ := by decide +kernel
example : (1.5 : Binary128).bits = 0x3FFF8000000000000000000000000000#_ := by decide +kernel
example : (1.5 : BFloat16).bits = 0x3FC0#_ := by decide +kernel
example : (1.5 : Float8E5M2).bits = 0x3E#_ := by decide +kernel

example : (1.25 + 1.5 : Binary128).bits = 0x40006000000000000000000000000000#_ := by decide +kernel
example : (1.5 * 2 : BFloat16).bits = 0x4040#_ := by decide +kernel
example : (1.5 * 2 : Float8E5M2).bits = 0x42#_ := by decide +kernel
example : (Binary32.equivF32 (1.5 : Binary32)).bits = 0x3FC00000 := by decide +kernel
example : (Binary64.equivF64 (1 / 3 : Binary64)).bits = 0x3FD5555555555555 := by decide +kernel

-- Midpoints on either side of an odd significand. A binary64 intermediate
-- would erase the last digit of the third input and incorrectly round down.
example : (1.00048828125 : Binary16).bits = 0x3C00#_ := by decide +kernel
example : (1.00146484375 : Binary16).bits = 0x3C02#_ := by decide +kernel
example : (1.00048828125000000001 : Binary16).bits = 0x3C01#_ := by decide +kernel
example : (1.00048828125000000001 : Binary64).datum = .fin false (2049 / 2048) := by decide +kernel

-- Cancellation, gradual underflow and overflow.
example : (1.5 * 2 - 3 : Binary16).bits = 0#_ := by decide +kernel
example : (6e-8 : Binary16).bits = 1#_ := by decide +kernel
example : (-1e-8 : Binary16).bits = 0x8000#_ := by decide +kernel
example : (Binary.ofRatWith .towardZero 65536 : Result Binary16) =
    ⟨⟨0x7BFF#_⟩, { overflow := true, inexact := true }⟩ := by decide +kernel
example : (Binary.ofRatWith .nearestTiesToAway (2049 / 2048) : Result Binary16).value.bits =
    0x3C01#_ := by decide +kernel
example : (65520 : Binary16).bits = 0x7C00#_ := by decide +kernel

example : (1 / 3 : Binary32).bits = 0x3EAAAAAB#_ := by decide +kernel
example : Binary.divWith .towardNegative (1 : Binary32) 3 =
    ⟨⟨0x3EAAAAAA#_⟩, { inexact := true }⟩ := by decide +kernel
example : (Binary.ofRatWith .towardNegative (-1 / 10) : Result Binary16).value.bits =
    0xAE67#_ := by decide +kernel
example : (Binary.ofRatWith .towardPositive (-1 / 10) : Result Binary16).value.bits =
    0xAE66#_ := by decide +kernel

-- Encoding equality, IEEE comparison and the arithmetic NaN policy are separate.
example : (0 : Binary16) ≠ -0 ∧ (0 : Binary16).equal (-0) := by decide +kernel
private def snan : Binary16 := ⟨0x7C01#_⟩
example : (snan == snan) = true := by decide +kernel
example : (-snan).bits = 0xFC01#_ ∧ snan.equal snan = false := by decide +kernel
example : Binary.addWith .nearestTiesToEven snan 1 =
    ⟨⟨0x7E00#_⟩, { invalidOperation := true }⟩ := by decide +kernel
example : (snan + 1).bits = 0x7E00#_ := by decide +kernel

example (x y : Binary32) : (Binary.mulWith .nearestTiesToEven (- -x) y).value = x * y := by
  simp

example (x y : Binary64) (m : RoundingMode) :
    Std.Deliver Std.Interchange.binary64.fmt .afterRounding m
      (Std.exactAdd m x.datum y.datum) (Binary.addWith m x y).value.datum
      (Binary.addWith m x y).flags :=
  Binary.deliver_spec m _

-- (1 + 2^-10) * (1 - 2^-10) - 1 = -2^-20, an exact binary16 subnormal.
-- Separate operations round the product to 1 and lose the entire residual.
private def a : Binary16 := ⟨0x3C01#_⟩
private def b : Binary16 := ⟨0x3BFE#_⟩
example : Binary.fmaWith .nearestTiesToEven a b (-1) =
    ⟨⟨0x8010#_⟩, {}⟩ := by decide +kernel
example : (a * b - 1).bits = 0#_ := by decide +kernel
example : Binary.fmaWith .towardNegative (1 : Binary16) 1 (-1) =
    ⟨⟨0x8000#_⟩, {}⟩ := by decide +kernel
-- No overflow from an unrepresentable intermediate product.
example : Binary.fmaWith .nearestTiesToEven (65504 : Binary16) 2 (-65504) =
    ⟨⟨0x7BFF#_⟩, {}⟩ := by decide +kernel
example : Binary.fmaWith .towardPositive (1 : Binary16) 1 ⟨0x1000#_⟩ =
    ⟨⟨0x3C01#_⟩, { inexact := true }⟩ := by decide +kernel

-- Infinity times zero with a quiet NaN addend signals invalid.
private def inf : Binary16 := ⟨0x7C00#_⟩
private def qnan : Binary16 := ⟨0xFE01#_⟩
example : Binary.fmaWith .nearestTiesToEven inf 0 qnan =
    ⟨⟨0x7E00#_⟩, { invalidOperation := true }⟩ := by decide +kernel

-- Irrational result on either side of the exact root, and exceptional inputs.
example : (Binary.sqrt (2 : Binary32)).bits = 0x3FB504F3#_ := by decide +kernel
example : Binary.sqrtWith .towardPositive (2 : Binary32) =
    ⟨⟨0x3FB504F4#_⟩, { inexact := true }⟩ := by decide +kernel
example : Binary.sqrtWith .towardZero (-0 : Binary64) =
    ⟨⟨0x8000000000000000#_⟩, {}⟩ := by decide +kernel
example : Binary.sqrtWith .nearestTiesToEven (-1 : Binary16) =
    ⟨⟨0x7E00#_⟩, { invalidOperation := true }⟩ := by decide +kernel
example : Binary.sqrtWith .nearestTiesToEven qnan = ⟨⟨0x7E00#_⟩, {}⟩ := by decide +kernel
example : Binary.sqrtWith .nearestTiesToEven (4 : Binary128) =
    ⟨⟨0x40000000000000000000000000000000#_⟩, {}⟩ := by decide +kernel

-- Narrowing at a midpoint and below the subnormal range. Widening a signaling NaN.
private def midpoint : Binary32 := ⟨0x3F801000#_⟩
example : (Binary.convert midpoint : Binary16).bits = 0x3C00#_ := by decide +kernel
example : (Binary.convertWith .nearestTiesToAway midpoint : Result Binary16) =
    ⟨⟨0x3C01#_⟩, { inexact := true }⟩ := by decide +kernel
example : (Binary.convertWith .towardPositive (⟨0x33000000#_⟩ : Binary32) : Result Binary16) =
    ⟨⟨1#_⟩, { underflow := true, inexact := true }⟩ := by decide +kernel
example : (Binary.convertWith .towardZero snan : Result Binary32) =
    ⟨⟨0x7FC00000#_⟩, { invalidOperation := true }⟩ := by decide +kernel
example : (Binary.convert (-0 : Binary16) : Binary32).bits = 0x80000000#_ := by decide +kernel

example (x y z : Binary32) :
    (Binary.sqrtWith .nearestTiesToEven (Binary.fmaWith .nearestTiesToEven x y z).value).value =
      Binary.sqrt (Binary.fma x y z) := by simp

example (x : Binary32) (y : Binary16) :
    (Binary.convertWith .nearestTiesToEven x : Result Binary16).value.fields = y.fields ↔
      Binary.convert x = y := by simp

open scoped Silmaril.Numeric.Ieee754.Binary

-- The real-valued relation itself has no executable decision procedure.
example : Std.OpSpec Std.Interchange.binary32.encoding
    (Std.NaNSpec.ofFun (fun _ => Std.Interchange.binary32.encoding.defaultNaN false))
    .afterRounding .towardNegative [(2 : Binary32).fields] (Std.exactSqrt (2 : Binary32).datum)
    (⟨0x3FB504F3#_⟩ : Binary32).fields { inexact := true } := by binary_verify

example : Std.OpSpec Std.Interchange.binary16.encoding
    (Std.NaNSpec.ofFun (fun _ => Std.Interchange.binary16.encoding.defaultNaN false))
    .afterRounding .nearestTiesToEven [a.fields, b.fields, (-1 : Binary16).fields]
    (Std.exactFma true .nearestTiesToEven a.datum b.datum (-1 : Binary16).datum)
    (⟨0x8010#_⟩ : Binary16).fields {} := by binary_verify

-- The literal's first sign is unary minus. Its second sign belongs to the exponent.
example : (-1.25e3 : Binary16) =
    (Binary.ofScientificWith .nearestTiesToEven true 125 false 1).value := by decide +kernel
example : (-1e-1 : Binary16) =
    (Binary.ofScientificWith .nearestTiesToEven true 1 true 1).value := by decide +kernel
example : (-0.0 : Binary16).bits = 0x8000#_ := by decide +kernel
example : (Binary.ofScientificWith .towardPositive true 0 true 30 : Result Binary16) =
    ⟨⟨0x8000#_⟩, {}⟩ := by decide +kernel

-- A negative midpoint and a negative input just beyond it. The intermediate
-- binary64 rounding hits the midpoint and loses the last decimal digit.
example : (Binary.ofScientificWith .nearestTiesToEven true 100048828125 true 11 :
    Result Binary16) = ⟨⟨0xBC00#_⟩, { inexact := true }⟩ := by decide +kernel
example : (Binary.ofScientificWith .nearestTiesToAway true 100048828125 true 11 :
    Result Binary16) = ⟨⟨0xBC01#_⟩, { inexact := true }⟩ := by decide +kernel
example : (-1.00048828125000000001 : Binary16).bits = 0xBC01#_ ∧
    (Binary.convert (-1.00048828125000000001 : Binary64) : Binary16).bits =
      0xBC00#_ := by decide +kernel

-- An exact least subnormal (2^-24) and a smaller, inexact magnitude.
example : (Binary.ofScientificWith .nearestTiesToEven false 59604644775390625 true 24 :
    Result Binary16) = ⟨⟨1#_⟩, {}⟩ := by decide +kernel
example : (Binary.ofScientificWith .towardNegative true 1 true 8 : Result Binary16) =
    ⟨⟨0x8001#_⟩, { underflow := true, inexact := true }⟩ := by decide +kernel
example : (Binary.ofScientificWith .towardPositive true 1 true 8 : Result Binary16) =
    ⟨⟨0x8000#_⟩, { underflow := true, inexact := true }⟩ := by decide +kernel
example : (Binary.ofScientificWith .nearestTiesToEven true 1 false 5 : Result Binary16) =
    ⟨⟨0xFC00#_⟩, { overflow := true, inexact := true }⟩ := by decide +kernel
example : (Binary.ofScientificWith .towardZero true 1 false 5 : Result Binary16) =
    ⟨⟨0xFBFF#_⟩, { overflow := true, inexact := true }⟩ := by decide +kernel

-- Apply the symbolic signed error theorem directly to Lean's literal notation.
example :
    let f := Std.Interchange.binary16.fmt
    let r := Precision.nearest f true (1e-1 : ℚ)
    (-1e-1 : Binary16).datum = .fin true r ∧
      |-r - (-1e-1 : ℚ)| ≤ Precision.errorBound f (1e-1 : ℚ) :=
  Binary.ofScientific_error (F := .binary16) true 1 true 1 (by decide +kernel)

-- IEEE remainder uses the even quotient at either parity of the lower integer.
example : Binary.remainderResult (5 : Binary16) 2 = ⟨1, {}⟩ := by decide +kernel
example : Binary.remainderResult (7 : Binary16) (-2) = ⟨-1, {}⟩ := by decide +kernel
example : Binary.remainderResult (-4 : Binary16) 2 = ⟨-0, {}⟩ := by decide +kernel
example : Binary.remainderResult (⟨3#_⟩ : Binary16) ⟨2#_⟩ =
    ⟨⟨0x8001#_⟩, {}⟩ := by decide +kernel
example : Binary.remainderResult (1 : Binary16) 0 =
    ⟨⟨0x7E00#_⟩, { invalidOperation := true }⟩ := by decide +kernel

-- Integral rounding retains a zero sign. Only the Exact variant adds inexact.
example : Binary.roundToIntegralWith .nearestTiesToEven false (-0.5 : Binary16) =
    ⟨-0, {}⟩ := by decide +kernel
example : Binary.roundToIntegralWith .nearestTiesToEven true (-0.5 : Binary16) =
    ⟨-0, { inexact := true }⟩ := by decide +kernel
example : Binary.roundToIntegralWith .nearestTiesToAway true (-0.5 : Binary16) =
    ⟨-1, { inexact := true }⟩ := by decide +kernel
example : Binary.roundToIntegralWith .towardZero false snan =
    ⟨⟨0x7E00#_⟩, { invalidOperation := true }⟩ := by decide +kernel

-- Check integer range after rounding. Invalid conversion suppresses inexact.
example : Binary.toIntWith .nearestTiesToEven .riscvSaturate (.signed 8) true (127.5 : Binary16) =
    ⟨127, { invalidOperation := true }⟩ := by decide +kernel
example : Binary.toIntWith .towardZero .riscvSaturate (.signed 8) true (127.5 : Binary16) =
    ⟨127, { inexact := true }⟩ := by decide +kernel
example : (Binary.ofIntWith .towardNegative (-2049) : Result Binary16) =
    ⟨-2050, { inexact := true }⟩ := by decide +kernel

-- The power itself can overflow in the target format while the scaled result fits.
example : Binary.scaleBWith .nearestTiesToEven (⟨1#_⟩ : Binary16) 24 = ⟨1, {}⟩ := by decide +kernel
example : Binary.scaleBWith .towardNegative (-1 : Binary16) (-25) =
    ⟨⟨0x8001#_⟩, { underflow := true, inexact := true }⟩ := by decide +kernel
example : Binary.logBResult (⟨1#_⟩ : Binary16) = ⟨-24, {}⟩ := by decide +kernel
example : Binary.logBResult (-0 : Binary16) = ⟨-inf, { divisionByZero := true }⟩ := by decide +kernel
example : Binary.logBResult (-inf) = ⟨inf, {}⟩ := by decide +kernel

-- Sign operations preserve payloads. Quiet comparisons signal on signaling NaNs only.
example : (Binary.copySign snan (-0)).bits = 0xFC01#_ := by decide +kernel
example : (Binary.abs qnan).bits = 0x7E01#_ := by decide +kernel
example : Binary.compareOp false qnan 1 = ⟨none, {}⟩ := by decide +kernel
example : Binary.compareOp false snan 1 = ⟨none, { invalidOperation := true }⟩ := by decide +kernel
example : Binary.compareOp true qnan 1 = ⟨none, { invalidOperation := true }⟩ := by decide +kernel
example : Binary.compareOp false (-0 : Binary16) 0 = ⟨some .eq, {}⟩ := by decide +kernel

-- The finite-result laws require no kernel evaluation of the input.
example (mode : RoundingMode) (x : Binary32) {s : Bool} {m : ℚ} (hx : x.datum = .fin s m) :
    (Binary.roundToIntegralWith mode false x).flags = {} :=
  (Binary.roundToIntegralWith_fin mode false (by decide +kernel) hx).2

example {F : Std.Interchange} (x y : Binary F) {a₁ a₂ : Bool} {m n : ℚ}
    (hx : x.datum = .fin a₁ m) (hy : y.datum = .fin a₂ n) (hn : n ≠ 0) :
    (Binary.remainderResult x y).flags = {} := by
  obtain ⟨_, _, _, _, hf, _⟩ := Binary.remainder_fin hx hy hn
  exact hf

-- Adjacent values neither overflow nor underflow when stepping to an
-- infinity or through a signed zero. From either zero, skip the other zero.
example : Binary.nextResult false (-0 : Binary16) = ⟨⟨1#_⟩, {}⟩ := by decide +kernel
example : Binary.nextResult true (0 : Binary16) = ⟨⟨0x8001#_⟩, {}⟩ := by decide +kernel
example : Binary.nextResult false (⟨0x8001#_⟩ : Binary16) = ⟨-0, {}⟩ := by decide +kernel
example : Binary.nextResult true (⟨1#_⟩ : Binary16) = ⟨0, {}⟩ := by decide +kernel
example : Binary.nextResult false (⟨0x7BFF#_⟩ : Binary16) = ⟨inf, {}⟩ := by decide +kernel
example : inf.nextUp = inf ∧ (-inf).nextDown = -inf := by decide +kernel
example : inf.nextDown.bits = 0x7BFF#_ ∧ (-inf).nextUp.bits = 0xFBFF#_ := by decide +kernel
example : (⟨0x03FF#_⟩ : Binary16).nextUp.bits = 0x0400#_ := by decide +kernel
example : (1 : Binary128).nextDown.bits = 0x3FFEFFFFFFFFFFFFFFFFFFFFFFFFFFFF#_ := by decide +kernel
example : Binary.nextResult true snan = ⟨⟨0x7E00#_⟩, { invalidOperation := true }⟩ := by decide +kernel
example : Binary.nextResult false qnan = ⟨⟨0x7E00#_⟩, {}⟩ := by decide +kernel

-- Total order distinguishes zeros and reverses payload/signaling order for negatives.
example : Binary.totalOrder (-0 : Binary16) 0 ∧ ¬ Binary.totalOrder (0 : Binary16) (-0) :=
  by decide +kernel
example : qnan.totalOrder (-snan) ∧ snan.totalOrder (-qnan) := by decide +kernel
example : (⟨0xFE02#_⟩ : Binary16).totalOrder qnan ∧ snan.totalOrderMag qnan := by decide +kernel

-- All eight recommended 2019 extrema, including both NaN policies and magnitude ties.
example : Binary.extremum .minimum (0 : Binary16) (-0) = -0 := by decide +kernel
example : Binary.extremumResult .maximum 1 qnan = ⟨⟨0x7E00#_⟩, {}⟩ := by decide +kernel
example : Binary.extremumResult .minimumNumber snan 1 =
    ⟨1, { invalidOperation := true }⟩ := by decide +kernel
example : Binary.extremumResult .maximumNumber qnan snan =
    ⟨⟨0x7E00#_⟩, { invalidOperation := true }⟩ := by decide +kernel
example : Binary.extremum .minimumMagnitude (-3 : Binary16) 2 = 2 := by decide +kernel
example : Binary.extremum .maximumMagnitude (-inf) 2 = -inf := by decide +kernel
example : Binary.extremum .minimumMagnitudeNumber (2 : Float8E5M2) (-2) = -2 := by decide +kernel
example : Binary.extremumResult .maximumMagnitudeNumber qnan (-0) = ⟨-0, {}⟩ := by decide +kernel

-- 1 + 2^-11 is a binary16 midpoint. Adding 2^-30 is enough to break
-- the tie, but binary32 addition followed by conversion misses the increment.
private def small : Binary32 := ⟨0x30800000#_⟩
example : Binary.addTo .binary16 midpoint small = ⟨⟨0x3C01#_⟩, { inexact := true }⟩ ∧
    (Binary.convert (midpoint + small) : Binary16).bits = 0x3C00#_ := by decide +kernel

-- Independent operand formats and one destination rounding.
example : Binary.subTo .binary16 (1 : Binary64) (1 : Binary32) .towardNegative =
    ⟨-0, {}⟩ := by decide +kernel
example : Binary.mulTo .binary32 (65504 : Binary16) (2 : Binary16) =
    ⟨131008, {}⟩ := by decide +kernel
example : Binary.divTo .bfloat16 (1 : Binary16) (-0 : Binary32) =
    ⟨⟨0xFF80#_⟩, { divisionByZero := true }⟩ := by decide +kernel
example : Binary.fmaTo .binary16 a (Binary.convert b : Binary32) (-1 : Binary64) =
    ⟨⟨0x8010#_⟩, {}⟩ := by decide +kernel
example : Binary.sqrtTo .binary16 (1099511627776 : Binary64) =
    ⟨inf, { overflow := true, inexact := true }⟩ := by decide +kernel
example : Binary.sqrtTo .binary32 snan =
    ⟨⟨0x7FC00000#_⟩, { invalidOperation := true }⟩ := by decide +kernel

example (x y : Binary64) : (Binary.mulTo .binary64 x y).value = x * y := by simp

example : Std.OpSpec Std.Interchange.binary16.encoding
    (Std.NaNSpec.ofFun (fun _ => Std.Interchange.binary16.encoding.defaultNaN false))
    .afterRounding .towardPositive [(2 : Binary32).fields] (Std.exactSqrt (2 : Binary32).datum)
    (⟨0x3DA9#_⟩ : Binary16).fields { inexact := true } := by binary_verify

-- In E5M2 the exponent -15 itself is not representable as a float.
example : Binary.logBInt .riscvSaturate (.signed 8) (⟨2#_⟩ : Float8E5M2) =
    ⟨-15, {}⟩ := by decide +kernel
example : Binary.logBInt .riscvSaturate (.signed 8) (-0 : Binary32) =
    ⟨-128, { invalidOperation := true }⟩ := by decide +kernel
example : Binary.logBInt .riscvSaturate (.signed 8) (⟨1#_⟩ : Binary32) =
    ⟨-128, { invalidOperation := true }⟩ := by decide +kernel
example : Binary.logBInt .saturateNaNZero (.signed 8) qnan =
    ⟨0, { invalidOperation := true }⟩ := by decide +kernel
example : Binary.logBInt .riscvSaturate (.signed 8) (-inf) =
    ⟨127, { invalidOperation := true }⟩ := by decide +kernel
example : Binary.fmaTo .binary32 inf (0 : Binary64) qnan =
    ⟨⟨0x7FC00000#_⟩, { invalidOperation := true }⟩ := by decide +kernel
