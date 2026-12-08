module

import Silmaril.Formats.Parser.Encoding.Thms

/-!
# One string format, three byte formats

`singleChar` admits a string made of exactly one character, with that
character as its AST.  Pulling it back along UTF-8, UTF-16LE, UTF-16BE and
BOM-detecting UTF-16 gives four byte formats.  They agree on the characters
they spell and differ on bytes.
-/

namespace Silmaril.Formats.Parser.Encoding.Examples

open Silmaril.Formats.Parser Silmaril.Formats.Parser.Encoding
open Silmaril.Formats.Utf16 (Endian)

/-- A string of exactly one character parses to that character. -/
def singleChar : StringParse Char := fun s c => s.toList = [c]

instance (s : String) (c : Char) : Decidable (singleChar s c) :=
  inferInstanceAs (Decidable (_ = _))

/-! ## The same character, different bytes -/

-- `A` (U+0041)
example : utf8Pull singleChar [0x41] 'A' := ⟨"A", by decide, rfl⟩
example : utf16Pull .little singleChar [0x41, 0x00] 'A' := ⟨"A", by decide, rfl⟩
example : utf16Pull .big singleChar [0x00, 0x41] 'A' := ⟨"A", by decide, rfl⟩

-- `é` (U+00E9)
example : utf8Pull singleChar [0xC3, 0xA9] 'é' := ⟨"é", by decide, rfl⟩
example : utf16Pull .little singleChar [0xE9, 0x00] 'é' := ⟨"é", by decide, rfl⟩
example : utf16Pull .big singleChar [0x00, 0xE9] 'é' := ⟨"é", by decide, rfl⟩

-- `😀` (U+1F600): four UTF-8 bytes, one UTF-16 surrogate pair
example : utf8Pull singleChar [0xF0, 0x9F, 0x98, 0x80] '😀' := ⟨"😀", by decide, rfl⟩
example : utf16Pull .little singleChar [0x3D, 0xD8, 0x00, 0xDE] '😀' := ⟨"😀", by decide, rfl⟩
example : utf16Pull .big singleChar [0xD8, 0x3D, 0xDE, 0x00] '😀' := ⟨"😀", by decide, rfl⟩

/-! ## The same bytes, different verdicts -/

/-- `41` is `A` in UTF-8 and is rejected by UTF-16 (odd length). -/
example : ¬ ParseAST.accepts (utf16Pull .little singleChar) [0x41] :=
  fun ⟨_, s, hs, _⟩ => utf16_odd_one .little 0x41 s hs

/-- `41 00` is `A` in UTF-16LE, `U+4100` in UTF-16BE, and two characters in UTF-8. -/
example : utf16Pull .big singleChar [0x41, 0x00] '䄀' := ⟨"䄀", by decide, rfl⟩

example : ¬ utf16Pull .big singleChar [0x41, 0x00] 'A' := by
  rintro ⟨s, hs, hr⟩
  have : Silmaril.Unicode.utf16? true [0x41, 0x00] = some "䄀" := by decide
  rw [show utf16 .big [0x41, 0x00] s = (Silmaril.Unicode.utf16? true [0x41, 0x00] = some s)
    from rfl, this] at hs
  cases hs
  exact absurd hr (by decide)

example : ¬ ParseAST.accepts (utf8Pull singleChar) [0x41, 0x00] := by
  rintro ⟨c, s, hs, hr⟩
  have : Silmaril.Unicode.utf8? [0x41, 0x00] = some "A\x00" := by decide
  rw [show utf8 [0x41, 0x00] s = (Silmaril.Unicode.utf8? [0x41, 0x00] = some s) from rfl,
    this] at hs
  cases hs
  change "A\x00".toList = [c] at hr
  rw [show "A\x00".toList = ['A', '\x00'] by decide] at hr
  simp at hr

/-- The UTF-8 and UTF-16 byte formats of `singleChar` are different. -/
example (e : Endian) : utf8Pull singleChar ≠ utf16Pull e singleChar :=
  utf8Pull_ne_utf16Pull (a := 'A') rfl e

/-! ## Strictness -/

/-- Overlong `C0 80` (a two-byte spelling of U+0000) is not UTF-8. -/
example : Silmaril.Unicode.utf8? [0xC0, 0x80] = none := by decide

/-- `ED A0 80` would spell the surrogate U+D800 and is not UTF-8. -/
example : Silmaril.Unicode.utf8? [0xED, 0xA0, 0x80] = none := by decide

/-- `F4 90 80 80` would spell U+110000 and is not UTF-8. -/
example : Silmaril.Unicode.utf8? [0xF4, 0x90, 0x80, 0x80] = none := by decide

/-- A lone high surrogate is not UTF-16LE. -/
example : Silmaril.Unicode.utf16? false [0x00, 0xD8] = none := by decide

/-- Rejected bytes are outside even the pull of `⊤`. -/
example : ¬ utf8Pull (⊤ : StringParse Char) [0xC0, 0x80] 'x' := by
  rintro ⟨s, hs, -⟩
  have : Silmaril.Unicode.utf8? [0xC0, 0x80] = none := by decide
  rw [show utf8 [0xC0, 0x80] s = (Silmaril.Unicode.utf8? [0xC0, 0x80] = some s) from rfl,
    this] at hs
  cases hs

/-! ## Byte-order marks -/

/-- UTF-8 keeps `EF BB BF`: it decodes to U+FEFF, so the text has two characters. -/
example : Silmaril.Unicode.utf8? [0xEF, 0xBB, 0xBF, 0x41] = some "\uFEFFA" := by decide

/-- Explicit-endian UTF-16LE keeps `FF FE` as U+FEFF. -/
example : Silmaril.Unicode.utf16? false [0xFF, 0xFE, 0x41, 0x00] = some "\uFEFFA" := by
  decide

/-- The BOM-detecting scheme drops the mark and reads the rest as little-endian. -/
example : utf16BomPull singleChar [0xFF, 0xFE, 0x41, 0x00] 'A' :=
  ⟨"A", (utf16Bom_little _ _).mpr (by decide), rfl⟩

/-- With a big-endian mark, the same two code-unit bytes are read big-endian. -/
example : utf16BomPull singleChar [0xFE, 0xFF, 0x00, 0x41] 'A' :=
  ⟨"A", (utf16Bom_big _ _).mpr (by decide), rfl⟩

/-- Without a mark, the scheme reads big-endian. -/
example : utf16BomPull singleChar [0x00, 0x41] 'A' := ⟨"A", by decide, rfl⟩

end Silmaril.Formats.Parser.Encoding.Examples
