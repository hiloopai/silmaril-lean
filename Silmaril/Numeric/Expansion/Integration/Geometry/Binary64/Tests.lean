module

import Silmaril.Numeric.Expansion.Integration.Geometry.Binary64.Thms

/-! # Filter hits, expansion residuals and rejected packed transforms -/

namespace Silmaril.Numeric.Expansion.Geometry

open Ieee754

private def one : Binary64 := ⟨0x3ff0000000000000#_⟩
private def plus : Binary64 := ⟨0x3ff0000000000001#_⟩ -- 1 + 2^-52
private def minus : Binary64 := ⟨0x3feffffffffffffe#_⟩ -- 1 - 2^-52
private def eps : Binary64 := ⟨0x3cb0000000000000#_⟩ -- 2^-52
private def tiny : Binary64 := ⟨1#_⟩
private def huge : Binary64 := ⟨0x7fefffffffffffff#_⟩

private def o : Point3 Binary64 := ⟨0, 0, -0⟩
private def a : Point3 Binary64 := ⟨one, 0, 0⟩
private def b : Point3 Binary64 := ⟨0, one, 0⟩
private def c : Point3 Binary64 := ⟨0, 0, one⟩
private def d : Point3 Binary64 := ⟨-one, 0, 0⟩

example : decide64 (.insphere a b c d o) = some ⟨.gt, .filter⟩ := by decide +kernel

-- Only the product residual survives: (1 + 2^-52)(1 - 2^-52) - 1 = -2^-104.
private def flat : Packed .binary64 := .orient3d ⟨plus, one, 0⟩ ⟨one, minus, 0⟩ c o

example : expansion? (backend64 .split) flat = some [⟨0xb970000000000000#_⟩] := by decide +kernel
example : decide64 flat = some ⟨.lt, .refinement⟩ := by decide +kernel
example : decide64 flat .fused = some ⟨.lt, .refinement⟩ := by decide +kernel

-- Unit circle and sphere. Displacing the test point tangentially by ε
-- changes its squared distance by ε², too little to change a rounded unit lift.
private def circle (x : Binary64) : Packed .binary64 :=
  .incircle ⟨one, 0⟩ ⟨0, one⟩ ⟨-one, 0⟩ ⟨x, -one⟩

private def sphere (x : Binary64) : Packed .binary64 :=
  .insphere a b c d ⟨x, 0, -one⟩

example : decide64 (circle 0) = some ⟨.eq, .refinement⟩ := by decide +kernel
example : decide64 (circle eps) = some ⟨.lt, .refinement⟩ := by decide +kernel
example : decide64 (sphere 0) = some ⟨.eq, .refinement⟩ := by decide +kernel
example : decide64 (sphere eps) .fused = some ⟨.lt, .refinement⟩ := by decide +kernel

-- Subnormal × 1 lies outside the split window but is aligned for FMA.
private def thin : Packed .binary64 := .orient3d a b ⟨0, 0, tiny⟩ o

example : decide64 thin = some ⟨.gt, .exact⟩ := by decide +kernel
example : decide64 thin .fused = some ⟨.gt, .refinement⟩ := by decide +kernel

-- No finite list of binary64 words can represent the required tiny².
example : decide64 (circle tiny) .fused = some ⟨.lt, .exact⟩ := by decide +kernel

-- Translation overflows, and the filter cannot resolve the thin dimension.
private def wide : Packed .binary64 := .orient3d ⟨huge, 0, 0⟩ b c ⟨-huge, 0, 0⟩

example : decide64 wide = some ⟨.gt, .exact⟩ := by decide +kernel
example : decide64 (sphere ⟨0x7ff0000000000001#_⟩) = none := by decide +kernel

end Silmaril.Numeric.Expansion.Geometry
