module

public import Silmaril.Formats.Compression.Lossless.Analysis.Ratio.Defs

/-! # Measures of text plaintexts

Explicit units for `String` plaintexts. Mathlib-free.

- `utf8Length s`: UTF-8 **bytes**. This is the default `Size String`, and it
  equals `String.utf8ByteSize` (`Thms.utf8Length_eq`).
- `utf16Length s`: UTF-16 **code units**. A scalar value below `U+10000` is one
  unit; a supplementary-plane value is a surrogate pair, two units.
- `utf16ByteLength s`: UTF-16 **bytes**, two per code unit, **without a byte
  order mark**. The count is the same for either byte order.

`String.length` counts Unicode scalar values (`Char`s), which is a third
unit. -/

@[expose] public section

namespace Silmaril.Formats.Compression.Lossless.Analysis

namespace Text

/-- UTF-16 code units of one scalar value. -/
def utf16Units (c : Char) : Nat := if c.val.toNat < 0x10000 then 1 else 2

/-- UTF-8 bytes. -/
def utf8Length (s : String) : Nat := (s.toList.map Char.utf8Size).sum

/-- UTF-16 code units. -/
def utf16Length (s : String) : Nat := (s.toList.map utf16Units).sum

/-- UTF-16 bytes without a byte order mark. -/
def utf16ByteLength (s : String) : Nat := 2 * utf16Length s

end Text

/-- Text is measured in UTF-8 bytes by default. -/
instance : Size String := ⟨Text.utf8Length⟩

end Silmaril.Formats.Compression.Lossless.Analysis
