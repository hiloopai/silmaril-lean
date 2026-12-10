module

import Silmaril.X86.Intrinsics.Variants.Thms

open Silmaril.X86.Intrinsics

private theorem w : Words 128 .word := Words.ofWidth .xmm .word
private theorem d : Words 128 .dword := Words.ofWidth .xmm .dword

example : w.unsignedDot d true 0xfffffffe 2 1 = 0xffffffff ∧
    w.unsignedDot d false 0xfffffffe 2 1 = 0 := by decide +kernel

example : (MM.piToSingle .towardPositive (42 <<< 64) 1).value =
    ((42 <<< 64) ||| 0x3f800000) := by decide +kernel

example : MM.shuffleBytes 1 0x8080808080808008 = 1 ∧ MM.align 8 7 3 = 7 := by decide +kernel
