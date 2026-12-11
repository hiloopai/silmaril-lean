module

import Silmaril.Numeric.Graphics.Bounds.Thms

open Silmaril.Numeric.Graphics Silmaril.Numeric.Ieee754
open Shader Bounds

private def cycleQ : Shader.Vec 4 Binary16 := splat 0.5

-- A unit quaternion cycles the axes. Zero and non-unit values do not rotate.
example : ((rotate? cycleQ ![2, 3, 5]).map (fun b => (b 0).center.bits)) = some 0x4500#_ := by
  decide +kernel
example : (toMat3? cycleQ).map (fun M => (M 0 1).center.bits) = some 0x3C00#_ := by
  decide +kernel
example : (rotate? (splat (0 : Binary16)) ![2, 3, 5]).isNone := by decide +kernel
example : (rotate? (splat (1 : Binary16)) ![2, 3, 5]).isNone := by decide +kernel
example : (inverse? (splat (-0 : Binary16))).isNone := by decide +kernel
example : (multiply? cycleQ ![⟨0x7E00#_⟩, 0, 0, 0]).isNone := by decide +kernel
example : (multiply? (F := .binary16) ![65504, 0, 0, 0] ![2, 0, 0, 0]).isNone := by decide +kernel

-- 1/3 is inexact. The encoded radius covers the roundoff.
example : ((inverse? (F := .binary16) ![3, 0, 0, 0]).map
  (fun b => (b 0).radius.bits != 0#_ && (b 0).contains (1/3 : ℚ))) = some true := by decide +kernel

-- Half a subnormal rounds to zero. The radius rounds away from zero.
example : ((round? .binary16 ![1/2^25]).map
  (fun b => ((b 0).center.bits, (b 0).radius.bits))) = some (0#_, 1#_) := by decide +kernel

-- In binary16, (2048 + 1) - 2048 loses the middle term.
private def a : Mat 3 2 Binary16 := ![![2048, 1], ![1, 2], ![-2048, 3]]

example : ((mulVec? a (splat 1)).map (fun b =>
  ((b 0).center.bits, (b 0).radius.bits, (b 1).center.bits, (b 1).radius.bits))) =
    some (0#_, 0x3C00#_, 0x4600#_, 0#_) := by decide +kernel

-- A ball just touching the origin cannot use the inverse bound.
example : separated (splat ⟨1, 1⟩) = false := by decide +kernel
example : separated (splat ⟨1, 1/2⟩) = true := by decide +kernel
