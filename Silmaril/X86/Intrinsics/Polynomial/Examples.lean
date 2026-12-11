module

import Silmaril.X86.Intrinsics.Polynomial.Thms

open Silmaril.X86.Intrinsics.Polynomial

example : mulByte 0x57 0x83 = 0xc1 := by decide +kernel

example : affineByte 0x0102040810204080 0xff 0xa5 = 0x5a := by decide +kernel

example : clmulBlock 0x11 (3 <<< 64) (3 <<< 64) = 5 := by decide +kernel

example : crc .word 0 0x1234 = crc .byte (crc .byte 0 0x34) 0x12 := by decide +kernel

example : inverseByte 0 = 0 ∧ inverseByte 0x53 = 0xca := by decide +kernel
