module

import Silmaril.Numeric.EFT.Product.Fused.Thms

/-! Guard decisions and packed results at rounding, range and lattice boundaries. -/

namespace Silmaril.Numeric.EFT.Product.Fused

open Ieee754

private def rn {F : Std.Interchange} (x : ℚ) : Binary F :=
  (Binary.ofRatWith .nearestTiesToEven x).value

private def tailFlags {F : Std.Interchange} (a b : Binary F) : Flags :=
  (Binary.fmaWith .nearestTiesToEven a b (-(a * b))).flags

-- 65504 < 251 * 261 = 65511 < 65520. Only the high multiplication is inexact.
private def largest : Binary16 := ⟨0x7bff#_⟩
example : (Binary.mulWith .nearestTiesToEven (251 : Binary16) 261).flags =
    { inexact := true } := by decide +kernel
example : tailFlags (251 : Binary16) 261 = {} := by decide +kernel
example : checked? (251 : Binary16) 261 = some ⟨largest, 7⟩ := by decide +kernel
example : checked? (-251 : Binary16) 261 = some ⟨-largest, -7⟩ := by decide +kernel

-- At the midpoint the high overflows. The FMA inexact flag alone cannot reject this.
example : tailFlags (252 : Binary16) 260 = {} := by decide +kernel
example : checked? (252 : Binary16) 260 = none := by decide +kernel
example : checked? (⟨0x7c00#_⟩ : Binary16) 0 = none := by decide +kernel
example : checked? (⟨0x7c01#_⟩ : Binary16) 1 = none := by decide +kernel
example : checked? (⟨0x7e01#_⟩ : Binary16) 1 = none := by decide +kernel

private def minSub : Binary16 := ⟨1#_⟩
private def maxSub : Binary16 := ⟨0x03ff#_⟩
example : checked? minSub 1 = some ⟨minSub, 0⟩ := by decide +kernel
example : (checked? maxSub 1023).map (·.lo) = some minSub := by decide +kernel
example : checked? minSub 0.5 = none := by decide +kernel
example : checked? (-0 : Binary16) 1 = some ⟨-0, 0⟩ := by decide +kernel

-- A rejected product with finite high cannot be saved by choosing other words.
example : ¬ ∃ c d : Binary16, ∃ u v, Add.value? c = some u ∧ Add.value? d = some v ∧
    u + v = (1 / 2 ^ 24 : ℚ) * (1 / 2) := by
  rw [← checked?_possible_iff (a := minSub) (b := 0.5) (h := 0)
    (x := 1 / 2 ^ 24) (y := 1 / 2) (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  decide +kernel

-- Same normal significands, one exponent apart. The first residual is the
-- least subnormal. The second is half of it, despite a normal high word.
private def nextOne : Binary16 := ⟨0x3c01#_⟩
private def scaled : Binary16 := ⟨0x2c01#_⟩
private def smaller : Binary16 := ⟨0x2801#_⟩
example : checked? scaled nextOne = some ⟨⟨0x2c02#_⟩, minSub⟩ := by decide +kernel
example : twoProd smaller nextOne = ⟨⟨0x2802#_⟩, 0⟩ := by decide +kernel
example : tailFlags smaller nextOne = { underflow := true, inexact := true } := by decide +kernel
example : checked? smaller nextOne = none := by decide +kernel

-- Verify distinct widths and exponent ranges without changing the guard.
example : checked? (1.25 : Float8E5M2) 1.25 = some ⟨1.5, 0.0625⟩ := by decide +kernel
example : checked? (⟨1#_⟩ : BFloat16) 0.5 = none := by decide +kernel
example : (checked? (⟨0x3f800001#_⟩ : Binary32) 1.5).map (·.lo) =
    some (rn (-1 / 2 ^ 24)) := by decide +kernel
example : (checked? (⟨0x3ff0000000000001#_⟩ : Binary64) 1.5).map (·.lo) =
    some (rn (-1 / 2 ^ 53)) := by decide +kernel
example : (checked? (rn (1 + 1 / 2 ^ 112) : Binary128) 1.5).map (·.lo) =
    some (rn (-1 / 2 ^ 113)) := by decide +kernel

end Silmaril.Numeric.EFT.Product.Fused
