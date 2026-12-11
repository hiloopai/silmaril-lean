module

import Silmaril.Numeric.EFT.Product.Thms

/-! Concrete packed results, including inexact high words and underflow boundaries. -/

namespace Silmaril.Numeric.EFT.Product

open Ieee754 DoubleDouble

private def nextOne : Binary64 := ⟨0x3ff0000000000001#_⟩
private def belowTwo : Binary64 := ⟨0x3fffffffffffffff#_⟩
private def minSub : Binary64 := ⟨1#_⟩
private def largest : Binary64 := ⟨0x7fefffffffffffff#_⟩

-- The split can carry across a binade and leave a negative low part.
example : split belowTwo = ⟨2, rn (-1 / 2 ^ 52)⟩ := by decide +kernel
example : split nextOne = ⟨1, rn (1 / 2 ^ 52)⟩ := by decide +kernel

-- Both corrections recover the nonzero low bit discarded by multiplication.
private def square : DoubleDouble := ⟨⟨0x3ff0000000000002#_⟩, rn (1 / 2 ^ 104)⟩
example : twoProd nextOne nextOne = square := by decide +kernel
example : twoProdFma nextOne nextOne = square := by decide +kernel
example : (twoProd (-belowTwo) nextOne).toRat? =
    some (-(2 - 1 / 2 ^ 52) * (1 + 1 / 2 ^ 52)) := by decide +kernel

-- An exact product halfway between two normals rounds up to the even neighbor.
example : (twoProd nextOne 1.5).lo = rn (-1 / 2 ^ 53) := by decide +kernel
example : (twoProdFma nextOne 1.5).lo = rn (-1 / 2 ^ 53) := by decide +kernel

-- Least-bit exponents -1022 and -52. The residual is exactly the least subnormal.
private def tiny : Binary64 := rn ((1 + 1 / 2 ^ 52) / 2 ^ 970)
example : (twoProd tiny nextOne).lo = minSub := by decide +kernel
example : (twoProdFma tiny nextOne).lo = minSub := by decide +kernel

-- The exponent-field theorem applies at its lower sum endpoint.
example : ∃ x y, value? tiny = some x ∧ value? nextOne = some y ∧
    (twoProd tiny nextOne).toRat? = some (x * y) :=
  twoProd_exact_of_fields tiny nextOne (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

-- The least normal splits exactly. At the upper split and sum bounds
-- the significand product still leaves a nonzero correction.
private def minNormal : Binary64 := ⟨0x0010000000000000#_⟩
example : split minNormal = ⟨minNormal, 0⟩ := by decide +kernel
private def large : Binary64 := rn ((1 + 1 / 2 ^ 52) * 2 ^ 994)
private def partner : Binary64 := rn ((1 + 1 / 2 ^ 52) * 2 ^ 27)
example : (twoProd large partner).lo = rn (2 ^ 917) := by decide +kernel

-- Halving tiny keeps the high word normal, but the half-subnormal residual rounds to zero.
private def smaller : Binary64 := rn ((1 + 1 / 2 ^ 52) / 2 ^ 971)
example : twoProdFma smaller nextOne = ⟨rn ((1 + 1 / 2 ^ 51) / 2 ^ 971), 0⟩ := by decide +kernel
example : (twoProd smaller nextOne).toRat? ≠
    some ((1 + 1 / 2 ^ 52) ^ 2 / 2 ^ 971) := by decide +kernel
example : (twoProdFma minSub 0.5).toRat? = some 0 := by decide +kernel
example : (twoProdFma minSub 1).hi = minSub := by decide +kernel
example : (twoProdFma (-0) 1).hi = -0 := by decide +kernel

-- Only the splitter overflows for largest times one. Both fail on product overflow.
example : (twoProd largest 1).toRat? = none := by decide +kernel
example : twoProdFma largest 1 = ⟨largest, 0⟩ := by decide +kernel
example : (twoProd largest 2).toRat? = none := by decide +kernel
example : (twoProdFma largest 2).toRat? = none := by decide +kernel
example : (twoProdFma ⟨0x7ff0000000000001#_⟩ 1).toRat? = none := by decide +kernel

end Silmaril.Numeric.EFT.Product
