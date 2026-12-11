module

import Silmaril.X86.Intrinsics.Products.Thms

open Silmaril.X86.Intrinsics

private theorem b : Words 128 .byte := Words.ofWidth .xmm .byte
private theorem w : Words 128 .word := Words.ofWidth .xmm .word
private theorem d : Words 128 .dword := Words.ofWidth .xmm .dword
private theorem q : Words 128 .qword := Words.ofWidth .xmm .qword

-- PMADDWD overflows on two pairs of most negative words.
example : w.dot d .signed .signed false 0 0x80008000 0x80008000 = 0x80000000 ∧
    b.dot w .unsigned .signed true 0 0xffff 0x7f7f = 0x7fff := by decide +kernel

-- Saturate after cancellation, even with a maximal signed accumulator.
example : b.dot d .unsigned .signed true 0x7fffffff 0x0101 0xff01 = 0x7fffffff :=
  by decide +kernel

example : q.madd52 true 7 0xfff8000000000000 2 = 8 ∧
    q.madd52 false 7 0xfff8000000000000 2 = 7 := by decide +kernel

example : Words.sad .xmm 0xff00000000000000ff 0 = 0xff00000000000000ff ∧
    Words.multiSad .xmm 0 1 0 = 1 ∧
    Words.doubleSad .xmm 0xe4 1 0 = 0x10001 := by decide +kernel
