module

import Silmaril.X86.Intrinsics.Permute.Thms

open Silmaril.X86.Intrinsics

private theorem b : Words 256 .byte := Words.ofWidth .ymm .byte
private theorem d : Words 256 .dword := Words.ofWidth .ymm .dword

private def halves : BitVec 256 := 0xbb <<< 128 ||| 0xaa

-- Byte index 16 selects the next block only for VPERMB.
example : b.pick (b.shuffle .bytes halves 0 16) 0 = 0xaa ∧
    b.pick (b.shuffle .perm halves 0 16) 0 = 0xbb ∧
    b.pick (b.shuffle .bytes halves 0 128) 0 = 0 := by decide +kernel

example : d.shuffle .perm2x128 halves 0 0 0x81 = 0xbb ∧
    d.pick (d.shuffle .permTwo halves 0xcc 8) 0 = 0xcc := by decide +kernel

example : b.compress 0x44332211 0xff0000 (.merge 10) = 0xff4422 ∧
    b.expand 0x4422 0xffffffff (.zero 10) = 0x44002200 := by decide +kernel
