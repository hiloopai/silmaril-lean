module

import Silmaril.Numeric.Approx.Complex.Disks.Thms

open Silmaril.Numeric.Approx Silmaril.Numeric.Ieee754

private def src : RatDisk := ⟨rect[0.1, -0.25], 0⟩

-- The stored radius pays the exact displacement of 1/10 on the E5M2 grid.
example : (RatDisk.round? .e5m2 .nearestTiesToEven src).map Ball.radius =
    some (1/160) := by decide +kernel
example : (RatDisk.round? .binary32 .nearestTiesToEven src).map
    (fun b => Rect.containsFinite b src.center) = some true := by decide +kernel
example : (RatDisk.round? .e5m2 .nearestTiesToEven ⟨rect[100000, 0], 0⟩).isNone := by
  decide +kernel

private def signed : Rect Literal := rect[⟨false, 1, true, 1⟩, ⟨true, 0, true, 1⟩]

example : (RatDisk.literal? Binary64 signed).map (fun e => e.center.im.bits.toNat) =
    some 0x8000000000000000 := by decide +kernel
example : (RatDisk.literal? Decimal32 signed).map Ball.radius = some 0 := by decide +kernel

private def a : RatDisk := ⟨rect[4, 2], 1/2⟩
private def b : RatDisk := ⟨rect[2, 0], 1⟩

example : (RatDisk.add a b).center = rect[6, 2] := by decide +kernel
example : (RatDisk.mul a b).radius = 15/2 := by decide +kernel
example : (RatDisk.div? a b).map Ball.center = some rect[2, 1] := by decide +kernel
example : (RatDisk.div? a b).map Ball.radius = some (7/2) := by decide +kernel
example : (RatDisk.div? a ⟨rect[1, 0], 1⟩).isNone := by decide +kernel
-- A coordinate-only guard would reject this disk.
example : Rect.contains ⟨rect[1, 1], 1⟩ 0 = false := by decide +kernel
example : (RatDisk.div? a ⟨rect[1, 1], 1⟩).isSome := by decide +kernel

example : (RatDisk.sub a b).center = rect[2, 2] := by decide +kernel
example : ((RatDisk.round? .e5m2 .nearestTiesToEven src).bind RatDisk.recover?).map
    (fun d => Rect.contains d src.center) = some true := by decide +kernel
