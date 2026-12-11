module

import Silmaril.Numeric.Expansion.Predicate.Defs

/-! # Executable orientation decisions, including the path taken -/

namespace Silmaril.Numeric.Expansion.Predicate

open Silmaril.Numeric.Ieee754

private abbrev P := Point .binary64
private def origin : P := ⟨⟨0#_⟩, ⟨0x8000000000000000#_⟩⟩
private def one : Binary64 := ⟨0x3ff0000000000000#_⟩
private def east : P := ⟨one, origin.y⟩
private def north : P := ⟨origin.x, one⟩

example : orient2d east north origin = some ⟨.gt, .filter⟩ := by decide +kernel
example : orient2d north east origin = some ⟨.lt, .filter⟩ := by decide +kernel
example : orient2d east ⟨-one, origin.x⟩ origin = some ⟨.eq, .exact⟩ := by decide +kernel

-- (1 + 2^-52)(1 - 2^-52) - 1 = -2^-104. The rounded center vanishes.
private def a : P := ⟨⟨0x3ff0000000000001#_⟩, one⟩
private def b : P := ⟨one, ⟨0x3feffffffffffffe#_⟩⟩

example : (estimate a b origin).center = 0 ∧
    orient2d a b origin = some ⟨.lt, .exact⟩ := by decide +kernel

-- With h = 2^-28, the exact determinant is (1 + 5h/8) - (1 + 3h/8)^2 < 0.
-- The rounded center is strictly POSITIVE. Its interval must prevent acceptance.
private def u : P := ⟨one, ⟨0x3ff0000000600000#_⟩⟩
private def v : P := ⟨⟨0x3ff0000000600000#_⟩, ⟨0x3ff0000000a00000#_⟩⟩

example : 0 < (estimate u v origin).center ∧
    orient2d u v origin = some ⟨.lt, .exact⟩ := by decide +kernel

-- Least subnormal squared, and a difference and product beyond the binary64 range.
private def tiny : Binary64 := ⟨1#_⟩
private def huge : Binary64 := ⟨0x7fefffffffffffff#_⟩

example : orient2d ⟨tiny, origin.y⟩ ⟨origin.x, tiny⟩ origin =
    some ⟨.gt, .exact⟩ := by decide +kernel

example : orient2d ⟨huge, tiny⟩ ⟨-huge, huge⟩ ⟨-huge, origin.y⟩ =
    some ⟨.gt, .filter⟩ := by decide +kernel

-- Largest subnormal times least normal. The product would round to zero in binary64.
example : orient2d ⟨⟨0x000fffffffffffff#_⟩, origin.y⟩ ⟨origin.x, ⟨0x0010000000000000#_⟩⟩
    origin = some ⟨.gt, .filter⟩ := by decide +kernel

-- Translating by a tiny nonzero ordinate breaks collinearity across the full exponent gap.
example : orient2d ⟨huge, huge⟩ ⟨-huge, -huge⟩ ⟨origin.x, tiny⟩ =
    some ⟨.lt, .exact⟩ := by decide +kernel

-- In binary16 least-quantum units the center and radius both equal 8.
private def halfPoint (x y : ℕ) : Point .binary16 := ⟨⟨.ofNat _ x⟩, ⟨.ofNat _ y⟩⟩

example : estimate (halfPoint 2 0) (halfPoint 0 4) (halfPoint 0 0) = ⟨8, 8⟩ ∧
    orient2d (halfPoint 2 0) (halfPoint 0 4) (halfPoint 0 0) =
      some ⟨.gt, .exact⟩ := by decide +kernel

example : (Estimate.mk (-8) 8).sign? = none := by decide +kernel

-- Ties round away from zero on the common grid.
example : Filter.rounded tiny 1 = 1 ∧ Filter.rounded (-tiny) 1 = -1 := by decide +kernel

-- Negative infinity, quiet NaN and signaling NaN, in different points.
example : orient2d ⟨⟨0xfff0000000000000#_⟩, one⟩ north origin = none ∧
    orient2d east ⟨one, ⟨0x7ff8000000000000#_⟩⟩ origin = none ∧
    orient2d east north ⟨⟨0x7ff0000000000001#_⟩, one⟩ = none := by decide +kernel

-- A minimal sound intermediate stage. A miss still reaches the full grid.
private def coincident : Refinement .binary64 := fun p _ r => if p = r then some .eq else none

example : Sound coincident := by
  intro p q r s _ _ _ hs
  unfold coincident at hs
  split_ifs at hs; simp_all [orientation, determinant]

example : orient2dWith coincident east north east = some ⟨.eq, .refinement⟩ ∧
    orient2dWith coincident a b origin = some ⟨.lt, .exact⟩ := by decide +kernel

end Silmaril.Numeric.Expansion.Predicate
