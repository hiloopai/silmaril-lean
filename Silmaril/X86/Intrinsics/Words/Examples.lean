module

import Silmaril.X86.Intrinsics.Words.Thms

open Silmaril.X86.Intrinsics

private theorem b : Words 128 .byte := Words.ofWidth .xmm .byte
private theorem d : Words 256 .dword := Words.ofWidth .ymm .dword

example : b.arith (.addSat .signed) 0x807f 0xff01 = 0x807f ∧
    b.arith (.addSat .unsigned) 0x807f 0xff01 = 0xff80 ∧
    b.arith .add 0x807f 0xff01 = 0x7f80 := by decide +kernel

example : b.cmp .signed 1 0xff7f 0 = 2 ∧ b.cmp .unsigned 1 0xff7f 0 = 0 := by decide +kernel

example : d.shift .left (.variableLane 0x2000000001) 0x100000001 = 2 ∧
    d.shift .rotateLeft (.imm 32) 42 = 42 := by decide +kernel

example : b.arith .abs 0 0xff80 = 0x0180 ∧ b.movMask 0x80007f80 = 9 := by decide +kernel

-- Truth table 0xF0 selects the destination. Only bit one of the mask is active.
example : d.ternlog 0xf0 0x123400000007 2 3 (.zero 2) = 0x123400000000 := by decide +kernel

example : K.test false 0x80#8 0x81 = (false, false) ∧
    K.unpack (n := 8) 0xaa11 0xbb22 = 0x1122 := by decide +kernel
