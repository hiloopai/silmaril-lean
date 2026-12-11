module

import Silmaril.Numeric.Ieee754.Integers.Binary.Thms

/-! # Existence and exclusion of packed integer encodings -/

open Silmaril.Numeric.Ieee754

-- No choice of bits can fill the first gap in binary64.
example (x : Binary64) : x.datum ≠ .fin false 9007199254740993 := by
  intro h
  have he := (Binary.integerExact_iff_exists (F := .binary64) 9007199254740993).mpr ⟨x, h⟩
  exact Std.Interchange.binary64.fmt.not_integerExact_succ (by decide +kernel) he

-- The next spaced magnitude has a finite encoding, also with negative sign.
example : ∃ x : Binary64, x.datum = .fin true 9007199254740994 := by
  simpa using (Binary.integerExact_iff_exists (F := .binary64) (-9007199254740994)).mp
    (Std.Interchange.binary64.fmt.integerExact_add_two (by decide) (by decide +kernel))

-- Even a finite result after overflow toward zero cannot represent the input.
example : (Binary.ofRatWith .towardZero 65536 : Result Binary16).value.datum ≠ .fin false 65536 :=
  fun h => (show ¬ (65536 : ℚ) ≤ Std.Interchange.binary16.fmt.maxFinite by decide +kernel)
    ((Binary.integerExact_iff_datum (F := .binary16) .towardZero 65536).mpr h).2
