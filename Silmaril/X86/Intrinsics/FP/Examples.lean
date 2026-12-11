module

import Silmaril.X86.Intrinsics.FP.Thms

open Silmaril.X86.Intrinsics Silmaril.Numeric.Ieee754

private theorem ps : FP 128 .binary32 := FP.ps .xmm
private theorem pd : FP 128 .binary64 := FP.pd .xmm
private def up := Rounding.supplied .towardPositive

-- Single and double midpoints above one. The result rounds upward.
example : (ps.arith .add up 0x3f800000 0x33800000).value =
    0x3f800001 := by decide +kernel
example : (pd.arith .add up 0x3ff0000000000000 0x3ca0000000000000).value =
    0x3ff0000000000001 := by decide +kernel

-- Only the low lane is active. The other divisions would signal invalid.
private def mixed := ps.arith .div up 0x3f800000 0 .packed (.merge 1) 0x8000000000000000

example : mixed.value =
    0x800000007f800000 := by decide +kernel
example : mixed.flags ⟨1, by decide⟩ =
    Flags.empty := by decide +kernel
example : mixed.raised =
    Flags.singleton .divisionByZero := by decide +kernel

-- Zeroing the scalar result still copies the first source above it.
example : (ps.arith .sqrt up 0x7f800001ffffffff 0xbf800000 .scalar (.zero 2)).value =
    0x7f80000100000000 := by decide +kernel

-- Embedded rounding suppresses newly raised exceptions.
example : (pd.arith .div (.embedded .towardPositive) 1 0 .scalar).raised =
    Flags.empty := by decide +kernel

-- (1 + 2^-23)(1 - 2^-23) - 1 = -2^-46. Separate nearest rounding would give zero.
private def fused := (FP.ps .ymm).fused .madd .o231 (.supplied .nearestTiesToEven)
  0xbf800000 0x3f800001 0x3f7ffffe

example : fused.value =
    0xa8800000 := by decide +kernel

-- x86 propagates this quiet NaN addend without signaling on infinity times zero.
private def special := (FP.ps .zmm).fused .madd .o132 up 0x7f800000 0x7fc00042 0

example : special.value =
    0x7fc00042 := by decide +kernel
example : special.raised =
    Flags.empty := by decide +kernel
