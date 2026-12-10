module

import Silmaril.Numeric.Unum.TypeI.Binary.Thms

open Silmaril.Numeric Silmaril.Numeric.Unum.TypeI
open Ieee754.Std.Interchange Approx

-- Componentwise smallest capacities for field-preserving translation.
example : [binary16, binary32, binary64, binary128, bfloat16, e5m2].map Env.forFormat =
    [⟨3, 4⟩, ⟨3, 5⟩, ⟨4, 6⟩, ⟨4, 7⟩, ⟨3, 3⟩, ⟨3, 1⟩] := by decide +kernel

-- The theorem quantifies over the entire binary128 word, including noncanonical NaNs.
example (x : Ieee754.Binary128) :
    (Word.ofBinary (Env.forFormat_fits binary128) x).Represents x.datum :=
  Word.ofBinary_spec _ _

private theorem fits16 : (⟨3, 4⟩ : Env).fits binary16 := by decide

private def half (n : Nat) : Ieee754.Binary16 := ⟨.ofNat _ n⟩

private def word (n : Nat) : Word ⟨3, 4⟩ := Word.ofBinary fits16 (half n)

example : (word 0x8000).sign = true ∧ (word 0x8000).pack ≠ (word 0).pack ∧
    (word 0x8000).near.toRat = 0 := by decide +kernel

example : (word 1).near.toRat = 1 / 16777216 ∧ (word 0x7bff).near.toRat = 65504 := by
  decide +kernel

-- Infinities require full widths, even when finite inputs use shorter fields.
example : word 0x7c00 = Word.special ⟨3, 4⟩ false false ∧
    word 0xfc00 = Word.special ⟨3, 4⟩ true false := by decide +kernel

-- NaN sign and payload are lost. Quiet and signaling are distinct words.
example : word 0xfe01 = word 0x7e00 ∧ word 0x7e00 = Word.special ⟨3, 4⟩ false true ∧
    word 0x7c01 = Word.special ⟨3, 4⟩ true true := by decide +kernel

-- Signed subnormal-to-normal carry. Both negative bounds are excluded.
example : enclose {word 0x83ff with ubit := true} =
    Value.finite '' Set.Ioo (-((1 / 16384 : ℚ) : ℝ)) (-((1023 / 16777216 : ℚ) : ℝ)) := by
  exact Word.enclose_adjacent fits16 (half 0x83ff) (half 0x8400) (s := true)
    (a := 1023 / 16777216) (b := 1 / 16384) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
