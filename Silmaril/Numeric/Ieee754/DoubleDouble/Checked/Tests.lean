module

import Silmaril.Numeric.Ieee754.DoubleDouble.Checked.Thms

/-! Kernel checks of the reference operations, their flags and their range. -/

namespace Silmaril.Numeric.Ieee754.DoubleDouble.Checked

private def minSub : Binary64 := ⟨1#_⟩
private def minNormal : Binary64 := ⟨0x0010000000000000#_⟩
private def largest : Binary64 := ⟨0x7fefffffffffffff#_⟩

-- A single binary64 parse would lose the last unit and spuriously report inexact.
example : ofRat 9.007199254740993e15 = ⟨some ⟨9007199254740992, 1⟩, {}⟩ := by decide +kernel
example : ofScientific (-90071992547409930) (-1) =
    ⟨some ⟨-9007199254740992, -1⟩, {}⟩ := by decide +kernel
example : (ofScientific 1 (-1)).flags = { inexact := true } := by decide +kernel
example : ofScientific (-1) (-400) =
    ⟨some ⟨0, 0⟩, { underflow := true, inexact := true }⟩ := by decide +kernel
example : ofScientific 1 309 = ⟨none, { overflow := true, inexact := true }⟩ := by decide +kernel

example : neg ⟨-0, -0⟩ = ⟨some ⟨0, 0⟩, {}⟩ := by decide +kernel
example : neg ⟨1, minSub⟩ = ⟨some ⟨-1, -minSub⟩, {}⟩ := by decide +kernel
example : sub ⟨1, minSub⟩ ⟨1, 0⟩ = ⟨some ⟨minSub, 0⟩, {}⟩ := by decide +kernel
example : mul ⟨1, rn (1 / 2 ^ 54)⟩ ⟨1, rn (-1 / 2 ^ 54)⟩ =
    ⟨some ⟨1, rn (-1 / 2 ^ 108)⟩, {}⟩ := by decide +kernel
example : div ⟨1, 0⟩ ⟨3, 0⟩ =
    ⟨some ⟨rn (1 / 3), rn (1 / (3 * 2 ^ 54))⟩, { inexact := true }⟩ := by decide +kernel

-- A normal product with a half-subnormal residual. The absolute error
-- reaches the floor and exceeds the pure relative bound.
private def q : ℚ := (1 / 2 ^ 1022) * (1 + 1 / 2 ^ 53)
example : mul ⟨minNormal, 0⟩ ⟨1, rn (1 / 2 ^ 53)⟩ =
    ⟨some ⟨minNormal, 0⟩, { inexact := true }⟩ := by decide +kernel
example : |1 / 2 ^ 1022 - q| = 1 / 2 ^ 1075 ∧
    (2 : ℚ) ^ (-106 : ℤ) * |q| < |1 / 2 ^ 1022 - q| := by decide +kernel

-- Underflow depends on loss and the final pair's magnitude.
example : div ⟨minSub, 0⟩ ⟨2, 0⟩ =
    ⟨some ⟨0, 0⟩, { underflow := true, inexact := true }⟩ := by decide +kernel
example : mul ⟨minSub, 0⟩ ⟨1, 0⟩ = ⟨some ⟨minSub, 0⟩, {}⟩ := by decide +kernel
example : mul ⟨largest, 0⟩ ⟨2, 0⟩ = ⟨none, { overflow := true, inexact := true }⟩ := by
  decide +kernel
example : add ⟨largest, 0⟩ ⟨rn (2 ^ 970), -1⟩ =
    ⟨none, { overflow := true, inexact := true }⟩ := by decide +kernel

-- A nonfinite operand takes precedence over the divisor check.
example : div ⟨⟨0x7ff0000000000000#_⟩, 0⟩ ⟨0, 0⟩ = invalid := by decide +kernel
example : sub ⟨1, 0⟩ ⟨0, ⟨0x7ff0000000000001#_⟩⟩ = invalid := by decide +kernel
example : div ⟨1, 0⟩ ⟨1, -1⟩ = ⟨none, { divisionByZero := true }⟩ := by decide +kernel
example : div ⟨1, -1⟩ ⟨-0, 0⟩ = invalid := by decide +kernel

end Silmaril.Numeric.Ieee754.DoubleDouble.Checked
