module

import Silmaril.Numeric.EFT.Add.Thms

/-! Kernel checks of individual rounded operations and error-free expansions. -/

namespace Silmaril.Numeric.EFT.Add

open Ieee754

private def halfGap : Binary64 := ⟨0x3ca0000000000000#_⟩ -- 2^-53
private def nextOne : Binary64 := ⟨0x3ff0000000000001#_⟩
private def minSub : Binary64 := ⟨1#_⟩
private def maxSub : Binary64 := ⟨0x000fffffffffffff#_⟩
private def minNormal : Binary64 := ⟨0x0010000000000000#_⟩
private def largest : Binary64 := ⟨0x7fefffffffffffff#_⟩

-- Midpoints with opposite rounding directions and the smaller gap below one.
example : fastTwoSum 1 halfGap = ⟨1, halfGap⟩ := by decide +kernel
example : twoSum halfGap nextOne = ⟨⟨0x3ff0000000000002#_⟩, -halfGap⟩ := by decide +kernel
example : fastTwoSum 1 (-halfGap) = ⟨⟨0x3fefffffffffffff#_⟩, 0⟩ := by decide +kernel

-- Tiny cancellation, a subnormal tail, and a sum just beyond maxFinite that rounds back.
example : twoSum (-maxSub) minNormal = ⟨minSub, 0⟩ := by decide +kernel
example : fastTwoSum largest minSub = ⟨largest, minSub⟩ := by decide +kernel
example : twoSum minSub largest = ⟨largest, minSub⟩ := by decide +kernel
example : fastTwoSum largest (-largest) = ⟨0, 0⟩ := by decide +kernel
example : (twoSum (-0 : Binary16) (-0)).hi = -0 := by decide +kernel

-- The smaller addend comes first. Both s and v round inexactly.
-- Both corrections are nonzero. FastTwoSum in this order returns the wrong low word.
private def small : Binary16 := ⟨0x0e00#_⟩ -- 3 * 2^-13
private def predOne : Binary16 := ⟨0x3bff#_⟩

example : small + 1 = 1 ∧ small + 1 - small = predOne := by decide +kernel
example : value? (small - (1 - predOne)) = some (-1 / 8192) ∧
    value? (1 - predOne) = some (1 / 2048) := by decide +kernel
example : twoSum small 1 = ⟨1, small⟩ := by decide +kernel
example : (fastTwoSum small 1).lo ≠ small := by decide +kernel

-- A finite sum does not ensure a finite virtual addend in the unordered algorithm.
private def top : Binary16 := ⟨0x7bff#_⟩

example : value? ((-48 : Binary16) + top) = some 65472 ∧
    value? ((-48 : Binary16) + top - (-48)) = none ∧
    value? (twoSum (-48) top).lo = none := by decide +kernel
example : fastTwoSum top (-48) = ⟨65472, -16⟩ := by decide +kernel
example : value? (fastTwoSum top top).hi = none := by decide +kernel
example : value? (⟨0x7c00#_⟩ : Binary16) = none ∧
    value? (⟨0x7c01#_⟩ : Binary16) = none := by decide +kernel

-- Discharge only input conditions to obtain a real expansion.
example : ∃ h l : ℚ, value? (twoSum small 1).hi = some h ∧
    value? (twoSum small 1).lo = some l ∧ (h : ℝ) + (l : ℝ) = ((3 / 8192 : ℚ) : ℝ) + (1 : ℚ) :=
  (twoSum_of_le (a := small) (b := 1) (x := 3 / 8192) (y := 1)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).real

end Silmaril.Numeric.EFT.Add
