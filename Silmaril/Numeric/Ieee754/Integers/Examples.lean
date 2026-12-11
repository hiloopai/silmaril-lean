module

import Silmaril.Numeric.Ieee754.Integers.Thms

/-! # Finite and safe integer boundaries -/

open Silmaril.Numeric.Ieee754

-- The exponent condition holds for every format exposed in the binary root.
example : [Std.Interchange.binary16, .binary32, .binary64, .binary128, .bfloat16, .e5m2].all
    (fun F => decide (F.fmt.prec ≤ F.fmt.emax)) = true := by decide +kernel

private abbrev f := Std.Interchange.binary64.fmt

example : f.IntegerSafe (-9007199254740991) :=
  (f.integerSafe_iff (by decide) _).mpr (by decide +kernel)

example : f.IntegerExact 9007199254740992 ∧ ¬ f.IntegerSafe 9007199254740992 := by
  rw [f.integerSafe_iff (by decide)]
  exact ⟨f.integerExact_of_le (by decide) (by decide +kernel), by decide +kernel⟩

example : ¬ f.IntegerExact (-9007199254740993) :=
  f.not_integerExact_succ (by decide +kernel)

example : f.IntegerExact 9007199254740994 :=
  f.integerExact_add_two (by decide) (by decide +kernel)

example : f.IntegerExact (2 ^ 100) :=
  (f.integerExact_iff _).mpr ⟨by decide +kernel, 1, 100, by decide +kernel, by decide +kernel⟩

-- At 2^54 the spacing doubles to four. Evenness alone no longer suffices.
example : ¬ f.IntegerExact (2 ^ 54 + 2) := by
  rw [f.integerExact_iff_dvd _ 2 (by decide +kernel) (by decide +kernel)]
  decide +kernel

-- A format with sufficient precision but insufficient exponent range.
private def short : Std.BinFormat := { prec := 4, emax := 2 }

example : ¬ short.IntegerExact 8 := fun h =>
  (show ¬ (8 : ℚ) ≤ short.maxFinite by decide +kernel) h.2

-- Conversion examples evaluate the packed word and the flags independently of the theorems.
example : (Binary.ofRatWith .nearestTiesToEven 9007199254740992 : Result Binary64) =
    ⟨⟨0x4340000000000000#_⟩, {}⟩ := by decide +kernel
example : (Binary.ofRatWith .nearestTiesToEven 9007199254740993 : Result Binary64) =
    ⟨⟨0x4340000000000000#_⟩, { inexact := true }⟩ := by decide +kernel
example : (Binary.ofRatWith .nearestTiesToEven (-9007199254740993) : Result Binary64) =
    ⟨⟨0xc340000000000000#_⟩, { inexact := true }⟩ := by decide +kernel
example : (Binary.ofRatWith .towardPositive 9007199254740993 : Result Binary64) =
    ⟨⟨0x4340000000000001#_⟩, { inexact := true }⟩ := by decide +kernel
example : (Binary.ofRatWith .nearestTiesToEven 9007199254740994 : Result Binary64) =
    ⟨⟨0x4340000000000001#_⟩, {}⟩ := by decide +kernel

-- Exactness extends to the largest finite binary16 integer. Overflow is inexact.
example : (Binary.ofRatWith .nearestTiesToEven 65504 : Result Binary16) =
    ⟨⟨0x7bff#_⟩, {}⟩ := by decide +kernel
example : (Binary.ofRatWith .nearestTiesToEven 65536 : Result Binary16) =
    ⟨⟨0x7c00#_⟩, { overflow := true, inexact := true }⟩ := by decide +kernel
