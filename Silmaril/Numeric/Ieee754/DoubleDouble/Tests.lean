module

import Silmaril.Numeric.Ieee754.DoubleDouble.Thms

/-! Kernel checks of encoding, cancellation, midpoint, range and precision boundaries. -/

namespace Silmaril.Numeric.Ieee754.DoubleDouble

private def minSub : Binary64 := ⟨1#_⟩
private def maxSub : Binary64 := ⟨0x000fffffffffffff#_⟩
private def minNormal : Binary64 := ⟨0x0010000000000000#_⟩
private def largest : Binary64 := ⟨0x7fefffffffffffff#_⟩

example : normalize? ⟨-0, -0⟩ = some ⟨0, 0⟩ := by decide +kernel
example : normalize? ⟨-maxSub, minNormal⟩ = some ⟨minSub, 0⟩ := by decide +kernel
example : normalize? ⟨largest, -largest⟩ = some ⟨0, 0⟩ := by decide +kernel
example : normalize? ⟨largest, minSub⟩ = some ⟨largest, minSub⟩ := by decide +kernel
example : normalize? ⟨largest, rn (2 ^ 970)⟩ = none := by decide +kernel
example : normalize? ⟨⟨0x7ff0000000000000#_⟩, 1⟩ = none := by decide +kernel
example : normalize? ⟨1, ⟨0x7ff0000000000001#_⟩⟩ = none := by decide +kernel

-- The first high round is finite, but rounding the residual puts the pair
-- on the overflow midpoint. The last normalization must reject it.
example : add? ⟨largest, 0⟩ ⟨rn (2 ^ 970), -1⟩ = none := by decide +kernel

-- Below 1 the half-gap is smaller than above 1.
example : normalize? ⟨1, rn (-1 / 2 ^ 53)⟩ =
    some ⟨⟨0x3fefffffffffffff#_⟩, 0⟩ := by decide +kernel

-- Rounding the residual moves the sum back to the midpoint. The even anchor is 1.
private def mid : DoubleDouble := ⟨1, rn (1 / 2 ^ 53)⟩
example : (split? (1 + 1 / 2 ^ 53 + 1 / 2 ^ 110)).map (·.hi.bits) =
    some 0x3ff0000000000001#_ := by decide +kernel
example : add? mid ⟨rn (1 / 2 ^ 110), 0⟩ = some mid := by decide +kernel

-- A separated tail survives beyond both contiguous significands.
private def sparse : ℚ := 1 + 1 / 2 ^ 120
example : (split? sparse).bind toRat? = some sparse := by decide +kernel
example : Std.BinFormat.x87Extended.grid.roundMagQ .nearestTiesToEven false sparse = 1 := by
  decide +kernel
example : Std.BinFormat.binary128.grid.roundMagQ .nearestTiesToEven false sparse = 1 := by
  decide +kernel

-- Conversely, half the least binary64 subnormal is exact in either wider format.
private def tiny : ℚ := 1 / 2 ^ 1075
example : Std.BinFormat.x87Extended.grid.roundMagQ .nearestTiesToEven false tiny = tiny := by
  decide +kernel
example : Std.BinFormat.binary128.grid.roundMagQ .nearestTiesToEven false tiny = tiny := by
  decide +kernel

example (x : DoubleDouble) : x.toRat? ≠ some tiny := by
  intro hx
  have hh : value? (rn tiny) = some 0 := by decide +kernel
  have hl := (normalize_exact hx hh).2.1
  change value? (rn (tiny - 0)) = some (tiny - 0) at hl
  rw [sub_zero, hh] at hl
  exact (by decide +kernel : some (0 : ℚ) ≠ some tiny) hl

-- Even near one, a binary128 residual can need more than 53 bits.
private def dense : ℚ := 1 + 1 / 2 ^ 54 + 1 / 2 ^ 112
example : Std.BinFormat.binary128.grid.roundMagQ .nearestTiesToEven false dense = dense := by
  decide +kernel

example (x : DoubleDouble) : x.toRat? ≠ some dense := by
  intro hx
  have hh : value? (rn dense) = some 1 := by decide +kernel
  have hl := (normalize_exact hx hh).2.1
  exact (by decide +kernel : value? (rn (dense - 1)) ≠ some (dense - 1)) hl

example : (2 : ℚ) ^ (-(Std.BinFormat.binary128.prec : ℤ)) < 2 ^ (-106 : ℤ) ∧
    (2 : ℚ) ^ (-106 : ℤ) < 2 ^ (-(Std.BinFormat.x87Extended.prec : ℤ)) := by decide +kernel

end Silmaril.Numeric.Ieee754.DoubleDouble
