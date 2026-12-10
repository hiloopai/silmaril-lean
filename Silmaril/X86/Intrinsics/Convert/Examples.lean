module

import Silmaril.X86.Intrinsics.Convert.Thms

open Silmaril.X86.Intrinsics Silmaril.Numeric.Ieee754

private theorem ps : FP 128 .binary32 := FP.ps .xmm
private theorem pd : FP 128 .binary64 := FP.pd .xmm
private theorem d : Words 128 .dword := Words.ofWidth .xmm .dword
private theorem w : Words 256 .word := Words.ofWidth .ymm .word
private theorem b : Words 256 .byte := Words.ofWidth .ymm .byte
private def up := Rounding.supplied .towardPositive

example : (Convert.toInt ps d .signed true up 0x3fc00000).value = 1 ∧
    (Convert.toInt ps d .signed false up 0x3fc00000).value = 2 := by decide +kernel

example : (Convert.toInt ps d .signed true up 0x7fc00000).value = 0x80000000 ∧
    (Convert.toInt ps d .unsigned true up 0x7fc00000).value = 0xffffffff := by decide +kernel

-- Two masked-off conversions merge, two unused high dwords clear.
private def narrow := Convert.fp pd ps up 0x7ff0000000000001 .packed 0 (-1) (.merge 0)

example : narrow.value = 0xffffffffffffffff ∧ narrow.raised = Flags.empty := by decide +kernel

example : (Convert.integral ps 10 .towardNegative 0 0x3fc00000).value = 0x40000000 ∧
    (Convert.integral ps 10 .towardNegative 0 0x3fc00000).raised = Flags.empty := by decide +kernel

-- PACKUS reads signed words. VPMOVUS reads unsigned words.
example : Convert.packSat w b .unsigned 0xffff (1 <<< 128) = 1 <<< 192 ∧
    Convert.resize w (Words.ofWidth .xmm .byte) .unsigned true 0xffff = 255 := by decide +kernel
