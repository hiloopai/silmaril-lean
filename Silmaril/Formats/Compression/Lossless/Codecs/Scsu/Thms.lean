module

public import Silmaril.Formats.Compression.Lossless.Codecs.Scsu.Defs
import Silmaril.Proofs.Formats.Compression.Lossless.Codecs.Scsu

/-! The UTF-8 lift has exactly the valid UTF-8 byte strings as its domain. -/

public section

namespace Silmaril.Formats.Compression.Lossless.Codecs.Scsu

open Silmaril.Formats.Compression.Scsu

/-- A byte string has an SCSU stored form exactly when it is valid UTF-8. -/
theorem utf8_domain (p : Bytes) : (∃ stored, utf8.rel stored p) ↔ (ByteArray.mk p.toArray).IsValidUTF8 := by
  apply Proofs.Formats.Compression.Lossless.Codecs.Scsu.utf8_domain

/-- Invalid UTF-8 has no stored form. -/
theorem utf8_invalid : ¬ ∃ stored, utf8.rel stored [0xFF] := by
  rw [utf8_domain]
  decide

end Silmaril.Formats.Compression.Lossless.Codecs.Scsu
