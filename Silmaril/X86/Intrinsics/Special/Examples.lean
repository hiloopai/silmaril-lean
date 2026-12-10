module

import Silmaril.X86.Intrinsics.Special.Thms

open Silmaril.X86.Intrinsics Silmaril.Numeric.Ieee754

private theorem ps : FP 128 .binary32 := FP.ps .xmm
private def rc := Rounding.supplied .nearestTiesToEven

-- Min selects negative zero rather than always selecting the second argument.
example : (ps.transform .range 4 rc 0x80000000 0).value = 0x80000000 := by decide +kernel

example : (ps.transform .getExp 0 rc 0 0 .scalar).value = 0xff800000 ∧
    (ps.transform .getExp 0 rc 0 0 .scalar).raised = Flags.empty := by decide +kernel

example : (FP.Special.mantissa 1 (2 : Binary32)).value.bits = 0x3f000000 ∧
    (FP.Special.scale .nearestTiesToEven (1 : Binary32) (-1.5)).value.bits = 0x3e800000 :=
  by decide +kernel

-- Round 1.375 to a half-integer, then compute the residual.
example : (ps.transform .rndScale 0x10 rc 0 0x3fb00000).value = 0x3fc00000 ∧
    (ps.transform .reduce 0x10 rc 0 0x3fb00000).value = 0xbe000000 := by decide +kernel

-- Zero selects nibble two. Its response and both exceptions are independent.
example : (ps.fixup 3 0 0 0xa00 .scalar).value = 0x3f800000 ∧
    (ps.fixup 3 0 0 0xa00 .scalar).raised =
      { invalidOperation := true, divisionByZero := true } := by decide +kernel

-- Beyond the exponent limit, directed overflow can deliver the largest finite number.
private def big := FP.Special.scale .towardZero (1 : Binary16) 8192
example : big.value.bits = 0x7bff ∧ big.flags = { overflow := true, inexact := true } :=
  by decide +kernel

-- Rounding down a tiny negative result reaches the least negative subnormal.
private def tiny := FP.Special.scale .towardNegative (-1 : Binary32) (-8192)
example : tiny.value.bits = 0x80000001 ∧ tiny.flags = { underflow := true, inexact := true } :=
  by decide +kernel
