module

import Silmaril.Numeric.Ieee754.Thms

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
