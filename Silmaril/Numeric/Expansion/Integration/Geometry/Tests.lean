module

import Silmaril.Numeric.Expansion.Integration.Geometry.Thms

/-! # Decisions on packed binary64 encodings -/

namespace Silmaril.Numeric.Expansion.Geometry

open Ieee754

private def z : Binary64 := ⟨0x8000000000000000#_⟩
private def one : Binary64 := ⟨0x3ff0000000000000#_⟩
private def above : Binary64 := ⟨0x3ff0000000000001#_⟩
private def below : Binary64 := ⟨0x3fefffffffffffff#_⟩
private def two : Binary64 := ⟨0x4000000000000000#_⟩
private def tiny : Binary64 := ⟨1#_⟩
private def huge : Binary64 := ⟨0x7fefffffffffffff#_⟩

private def o : Point3 Binary64 := ⟨z, z, z⟩
private def a : Point3 Binary64 := ⟨one, z, z⟩
private def b : Point3 Binary64 := ⟨z, one, z⟩
private def c : Point3 Binary64 := ⟨z, z, one⟩
private def d : Point3 Binary64 := ⟨-one, z, z⟩

example : decideGrid (.orient3d a b c o) = some ⟨.gt, .filter⟩ := by decide +kernel
example : decideGrid (.orient3d b a c o) = some ⟨.lt, .filter⟩ := by decide +kernel
example : decideGrid (.orient3d a b d o) = some ⟨.eq, .exact⟩ := by decide +kernel

-- Wrong rounded sign. The xy minor is (1+5h/8) - (1+3h/8)^2 < 0 with h = 2^-28.
private def cancellation : Packed .binary64 :=
  .orient3d ⟨one, ⟨0x3ff0000000600000#_⟩, z⟩
    ⟨⟨0x3ff0000000600000#_⟩, ⟨0x3ff0000000a00000#_⟩, z⟩ c o

example : 0 < (estimate cancellation).center ∧
    decideGrid cancellation = some ⟨.lt, .exact⟩ := by decide +kernel

-- The translated x difference overflows binary64 and the z coordinate is subnormal.
private def extremes : Packed .binary64 :=
  .orient3d ⟨huge, z, z⟩ ⟨z, huge, z⟩ ⟨z, z, tiny⟩ ⟨-huge, z, z⟩

example : decideGrid extremes = some ⟨.gt, .exact⟩ := by decide +kernel

private def circle (r : Binary64) : Packed .binary64 :=
  .incircle ⟨one, z⟩ ⟨z, one⟩ ⟨-one, z⟩ ⟨z, -r⟩

private def sphere (r : Binary64) : Packed .binary64 :=
  .insphere a b c d ⟨z, z, -r⟩

-- Unit circle and sphere. The predecessor and successor of 1 have different spacings.
example : decideGrid (circle z) = some ⟨.gt, .filter⟩ := by decide +kernel
example : decideGrid (circle two) = some ⟨.lt, .filter⟩ := by decide +kernel
example : decideGrid (circle one) = some ⟨.eq, .exact⟩ := by decide +kernel
example : decideGrid (circle below) = some ⟨.gt, .exact⟩ := by decide +kernel
example : decideGrid (circle above) = some ⟨.lt, .exact⟩ := by decide +kernel

example : decideGrid (sphere z) = some ⟨.gt, .filter⟩ := by decide +kernel
example : decideGrid (sphere two) = some ⟨.lt, .filter⟩ := by decide +kernel
example : decideGrid (sphere one) = some ⟨.eq, .exact⟩ := by decide +kernel
example : decideGrid (sphere below) = some ⟨.gt, .exact⟩ := by decide +kernel
example : decideGrid (sphere above) = some ⟨.lt, .exact⟩ := by decide +kernel
example : decideGrid (.insphere b a c d o) = some ⟨.lt, .filter⟩ := by decide +kernel
example : decideGrid (.incircle ⟨z, one⟩ ⟨one, z⟩ ⟨-one, z⟩ ⟨z, z⟩) =
    some ⟨.lt, .filter⟩ := by decide +kernel

-- Least-subnormal fourth and fifth powers are positive even below the packed range.
example : decideGrid (.incircle ⟨tiny, z⟩ ⟨z, tiny⟩ ⟨-tiny, z⟩ ⟨z, z⟩) =
    some ⟨.gt, .exact⟩ := by decide +kernel
example : decideGrid (.insphere ⟨tiny, z, z⟩ ⟨z, tiny, z⟩ ⟨z, z, tiny⟩ ⟨-tiny, z, z⟩ o) =
    some ⟨.gt, .exact⟩ := by decide +kernel

-- Infinities, quiet and signaling NaNs in different coordinate slots.
example : decideGrid (.orient3d a b ⟨z, ⟨0xfff0000000000000#_⟩, one⟩ o) = none := by decide +kernel
example : decideGrid (circle ⟨0x7ff8000000000001#_⟩) = none := by decide +kernel
example : decideGrid (sphere ⟨0x7ff0000000000001#_⟩) = none := by decide +kernel

end Silmaril.Numeric.Expansion.Geometry
