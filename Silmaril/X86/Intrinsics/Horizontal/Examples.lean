module

import Silmaril.X86.Intrinsics.Horizontal.Thms

open Silmaril.X86.Intrinsics Silmaril.Numeric.Ieee754

private theorem ps : FP 256 .binary32 := FP.ps .ymm
private def rc := RoundingMode.nearestTiesToEven
private def x := (0x40000000#256 <<< 128) ||| 0x3f800000
private def y := (0x40400000#256 <<< 128) ||| 0x40800000

-- The second source's first pair lands at lane 2 and the upper block restarts at lane 4.
example : (ps.pick (ps.horizontal false rc x y).value 2).bits = 0x40800000 ∧
    (ps.pick (ps.horizontal false rc x y).value 4).bits = 0x40000000 := by decide +kernel

example : (ps.dot 0x11 rc x y).value = (0x40c00000 <<< 128 ||| 0x40800000) := by decide +kernel

-- The low nibble does not gate arithmetic. The high nibble does.
example : (ps.dot 0x10 rc 0x7f800000 0).value = 0 ∧
    (ps.dot 0x10 rc 0x7f800000 0).raised.invalidOperation ∧
    (ps.dot 0x0f rc 0x7f800000 0).raised = Flags.empty := by decide +kernel

example : Words.minPos 0x00010002 = 0x20000 := by decide +kernel
