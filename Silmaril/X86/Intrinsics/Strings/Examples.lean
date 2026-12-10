module

import Silmaril.X86.Intrinsics.Strings.Thms

open Silmaril.X86.Intrinsics

-- Equal-any, lowest index, bit mask. Explicit negative lengths use their magnitude.
example : Strings.compare 0 0x62 0x626162 (some (-1, 3)) =
    ⟨0, 5, true, true, true, true⟩ := by decide +kernel

-- Highest match with an expanded word mask.
example : (Strings.compare 65 1 0x000100020001).index = 2 ∧
    (Strings.compare 65 1 0x000100020001).mask = 0xffff0000ffff := by decide +kernel

-- Equal-each: masked negation preserves both-invalid positions.
example : (Strings.compare 0x38 0x41 0x41).mask = 0xfffe ∧
    (Strings.compare 0x18 0x41 0x41).index = 16 := by decide +kernel

-- An ordered prefix that reaches the image boundary still matches.
example : (Strings.compare 12 0x4241 (0x41 <<< 120) (some (2, 16))).index = 15 :=
  by decide +kernel

-- Signed inclusive range [-2, 2].
example : (Strings.compare 6 0x02fe 0xff).mask = 1 := by decide +kernel
