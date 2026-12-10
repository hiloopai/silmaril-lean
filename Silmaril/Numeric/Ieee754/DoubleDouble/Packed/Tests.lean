module

import Silmaril.Numeric.Ieee754.DoubleDouble.Packed.Thms

/-! Kernel checks of the packed path, reference fallback and final flags. -/

namespace Silmaril.Numeric.Ieee754.DoubleDouble.Packed

private def minSub : Binary64 := ⟨1#_⟩
private def largest : Binary64 := ⟨0x7fefffffffffffff#_⟩
private def mid : DoubleDouble := ⟨1, rn (1 / 2 ^ 53)⟩

-- The packed addition discards half an ulp. The tail retains it exactly.
example : (Binary.addWith .nearestTiesToEven mid.hi mid.lo).flags.inexact = true := by
  decide +kernel
example : tryNormalize? mid = some mid := by decide +kernel
example : normalize mid = ⟨some mid, {}⟩ := by decide +kernel

-- Both raw output words can be negative zero.
example : EFT.Add.fastTwoSum (-0 : Binary64) (-0) = ⟨-0, -0⟩ := by decide +kernel
example : tryNormalize? ⟨-0, -0⟩ = some ⟨0, 0⟩ := by decide +kernel
example : tryNormalize? ⟨1, -0⟩ = some ⟨1, 0⟩ := by decide +kernel

example : tryNormalize? ⟨largest, -largest⟩ = some ⟨0, 0⟩ := by decide +kernel
example : tryNormalize? ⟨⟨0x0010000000000000#_⟩, ⟨0x800fffffffffffff#_⟩⟩ =
    some ⟨minSub, 0⟩ := by decide +kernel
example : tryNormalize? ⟨largest, minSub⟩ = some ⟨largest, minSub⟩ := by decide +kernel

-- Order failure is recoverable. Overflow and nonfinite operands reject.
example : tryNormalize? ⟨minSub, 1⟩ = none := by decide +kernel
example : normalize ⟨minSub, 1⟩ = ⟨some ⟨1, minSub⟩, {}⟩ := by decide +kernel
example : tryNormalize? ⟨largest, rn (2 ^ 970)⟩ = none := by decide +kernel
example : normalize ⟨largest, rn (2 ^ 970)⟩ =
    ⟨none, { overflow := true, inexact := true }⟩ := by decide +kernel
example : normalize ⟨⟨0x7ff0000000000000#_⟩, 1⟩ = Checked.invalid := by decide +kernel
example : normalize ⟨1, ⟨0x7ff0000000000001#_⟩⟩ = Checked.invalid := by decide +kernel

end Silmaril.Numeric.Ieee754.DoubleDouble.Packed
