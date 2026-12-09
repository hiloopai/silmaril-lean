module

public import Silmaril.Formats.Compression.Lossless.Analysis.Text.Defs
import Silmaril.Proofs.Formats.Compression.Lossless.Analysis.Text

/-! Laws of the text measures. Mathlib-free.

- UTF-8 length agrees with `String.utf8ByteSize`.
- Both measures are additive and vanish exactly on the empty string.
- A string of `k` scalar values has between `k` and `4k` UTF-8 bytes, and
  between `k` and `2k` UTF-16 code units.
- ASCII scalar values take one UTF-8 byte and one UTF-16 unit.
  Supplementary-plane values take four UTF-8 bytes and two UTF-16 units (a
  surrogate pair). Other BMP values take one UTF-16 unit. -/

public section

namespace Silmaril.Formats.Compression.Lossless.Analysis.Text

/-- UTF-8 length is core's byte size. -/
theorem utf8Length_eq (s : String) : utf8Length s = s.utf8ByteSize := by
  apply Proofs.Formats.Compression.Lossless.Analysis.Text.utf8Length_eq

/-- UTF-8 length is additive. -/
theorem utf8Length_append (s t : String) : utf8Length (s ++ t) = utf8Length s + utf8Length t := by
  apply Proofs.Formats.Compression.Lossless.Analysis.Text.utf8Length_append

/-- UTF-16 length is additive. -/
theorem utf16Length_append (s t : String) : utf16Length (s ++ t) = utf16Length s + utf16Length t := by
  apply Proofs.Formats.Compression.Lossless.Analysis.Text.utf16Length_append

/-- Zero UTF-8 bytes exactly for the empty string. -/
theorem utf8Length_eq_zero_iff (s : String) : utf8Length s = 0 ↔ s = "" := by
  apply Proofs.Formats.Compression.Lossless.Analysis.Text.utf8Length_eq_zero_iff

/-- Zero UTF-16 units exactly for the empty string. -/
theorem utf16Length_eq_zero_iff (s : String) : utf16Length s = 0 ↔ s = "" := by
  apply Proofs.Formats.Compression.Lossless.Analysis.Text.utf16Length_eq_zero_iff

/-- Between one and four UTF-8 bytes per scalar value. -/
theorem utf8Length_bounds (s : String) : s.length ≤ utf8Length s ∧ utf8Length s ≤ 4 * s.length := by
  apply Proofs.Formats.Compression.Lossless.Analysis.Text.utf8Length_bounds

/-- Between one and two UTF-16 units per scalar value. -/
theorem utf16Length_bounds (s : String) : s.length ≤ utf16Length s ∧ utf16Length s ≤ 2 * s.length := by
  apply Proofs.Formats.Compression.Lossless.Analysis.Text.utf16Length_bounds

/-- ASCII: one UTF-8 byte and one UTF-16 unit. -/
theorem ascii_units {c : Char} (ascii : c.val ≤ 127) : c.utf8Size = 1 ∧ utf16Units c = 1 := by
  apply Proofs.Formats.Compression.Lossless.Analysis.Text.ascii_units; assumption

/-- Supplementary planes: four UTF-8 bytes and a two-unit surrogate pair. -/
theorem supplementary_units {c : Char} (supp : 0xffff < c.val) : c.utf8Size = 4 ∧ utf16Units c = 2 := by
  apply Proofs.Formats.Compression.Lossless.Analysis.Text.supplementary_units; assumption

/-- The Basic Multilingual Plane: one UTF-16 unit. -/
theorem bmp_utf16Units {c : Char} (bmp : c.val ≤ 0xffff) : utf16Units c = 1 := by
  apply Proofs.Formats.Compression.Lossless.Analysis.Text.bmp_utf16Units; assumption

/-- An ASCII string has as many UTF-8 bytes and UTF-16 units as scalar values. -/
theorem ascii_lengths {s : String} (ascii : ∀ c ∈ s.toList, c.val ≤ 127) :
    utf8Length s = s.length ∧ utf16Length s = s.length := by
  apply Proofs.Formats.Compression.Lossless.Analysis.Text.ascii_lengths; assumption

/-- UTF-16 bytes are twice the code units. -/
theorem utf16ByteLength_eq (s : String) : utf16ByteLength s = 2 * utf16Length s := rfl

/-- The default text measure is UTF-8 bytes. -/
theorem size_eq (s : String) : Size.size s = utf8Length s := rfl

end Silmaril.Formats.Compression.Lossless.Analysis.Text
