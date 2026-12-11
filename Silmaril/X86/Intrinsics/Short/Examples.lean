module

import Silmaril.X86.Intrinsics.Short.Thms

open Silmaril.X86.Intrinsics Silmaril.Numeric.Ieee754

example : (Short.toBF ⟨0x80000001⟩).bits = 0x8000 ∧
    (Short.toBF ⟨0x3f808000⟩).bits = 0x3f80 := by decide +kernel

example : Short.narrowTwo .xmm 0x3f800000 0x40000000 0 = (0x3f80 <<< 64 ||| 0x4000) :=
  by decide +kernel

-- The low NaN overrides the high NaN.
example : (Short.dotBF .xmm 0 0x7fc27fc1 0).value = 0x7fc10000 := by decide +kernel

-- (1+i)^2 = 2i. Conjugating the second operand instead yields 2.
private def z := 0x3c003c00#32

example : (Short.complexPair false false .nearestTiesToEven 0 z z).value = 0x40000000 ∧
    (Short.complexPair false true .nearestTiesToEven 0 z z).value = 0x4000 := by decide +kernel
