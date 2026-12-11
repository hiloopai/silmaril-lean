module

import Silmaril.X86.Intrinsics.Reduction.Thms

open Silmaril.X86.Intrinsics Silmaril.Numeric.Ieee754

private theorem ps : FP 512 .binary32 := FP.ps .zmm
private def rc := RoundingMode.nearestTiesToEven

-- 2^24 and -2^24 cancel across the two halves before adding lane one's 1.
private def cancel := 0x3f8000004b800000#512 ||| (0xcb800000 <<< 256)

example : (Reduction.fp ps .add rc cancel).value.bits = 0x3f800000 ∧
    (Reduction.fp ps .add rc cancel).flags = Flags.empty := by decide +kernel

-- Inactive signaling NaN. The Guide substitutes the largest finite value for MIN.
example : (Reduction.fp ps .min rc 0x7f800001 (.merge 0)).value.bits = 0x7f7fffff ∧
    (Reduction.fp ps .min rc 0x7f800001 (.merge 0)).flags = Flags.empty := by decide +kernel

example : Reduction.words (Words.ofWidth .ymm .byte) .add
    (255 ||| (2 <<< 248)) (.zero 0x80000001) = 1 := by decide +kernel
