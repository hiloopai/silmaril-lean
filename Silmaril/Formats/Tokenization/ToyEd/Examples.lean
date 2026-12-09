module

import Silmaril.Formats.Tokenization.ToyEd.Thms

namespace Silmaril.Formats.Tokenization.ToyEd

private def mip : Word := (Word.ofString? "mip").get (by decide +kernel)
private def miped : Word := (Word.ofString? "miped").get (by decide +kernel)
private def titleMiped : Word := (Word.ofString? "Miped").get (by decide +kernel)
private def mixedMiped : Word := (Word.ofString? "MiPeD").get (by decide +kernel)

-- Erasing the suffix identifies distinct compound tokens from accepted inputs.
example : normalizeStem mip = normalizeStem miped ∧
    normalizeCompound mip ≠ normalizeCompound miped := by decide +kernel

-- Erasing case identifies distinct occurrences with the same suffix.
example : normalizeCompound miped = normalizeCompound mixedMiped ∧
    normalizeCased miped ≠ normalizeCased mixedMiped := by decide +kernel

example : (normalizeCased mixedMiped).spelling?.map (·.toAscii.toString) = some "MiPeD" := by
  decide +kernel

example : ({ normalizeCased mixedMiped with cases := [.upper] }).spelling? = none := by
  decide +kernel

-- One initial case value preserves "Miped" but loses the interior capitals of "MiPeD".
example :
    ((normalizeCompound mixedMiped).withInitialCase .upper).spelling? = some titleMiped ∧
      titleMiped ≠ mixedMiped := by decide +kernel

-- Insufficient stem length, and two terminal copies (only the last one splits).
example : (Word.ofString? "aEd").map (normalizeCompound · |>.suffix) = some .none := by
  decide +kernel

example :
    (Word.ofString? "mipEdED").map normalizeCompound = some ⟨[12, 8, 15, 4, 3], .ed⟩ := by
  decide +kernel

-- ASCII bytes match the Unicode spelling of the same occurrence.
example : Word.ofBytes? [0x4D, 0x69, 0x50, 0x65, 0x44] = some mixedMiped := by decide +kernel

-- A valid UTF-8 encoding of a non-ASCII scalar is still outside this profile.
example : Word.ofBytes? [0xC3, 0xA9] = none ∧ Word.ofString? "é" = none := by decide +kernel

example : Word.ofString? "" = none ∧ Word.ofString? "mip2" = none := by decide +kernel

end Silmaril.Formats.Tokenization.ToyEd
