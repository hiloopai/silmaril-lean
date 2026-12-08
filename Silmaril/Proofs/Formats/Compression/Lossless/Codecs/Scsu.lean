module

public import Silmaril.Formats.Compression.Lossless.Codecs.Scsu.Defs

public section

namespace Silmaril.Proofs.Formats.Compression.Lossless.Codecs.Scsu

open Silmaril.Formats.Compression.Lossless
open Silmaril.Formats.Compression.Lossless.Codecs.Scsu
open Silmaril.Formats.Compression.Scsu

theorem utf8_domain (p : Bytes) : (∃ stored, utf8.rel stored p) ↔ (ByteArray.mk p.toArray).IsValidUTF8 := by
  constructor
  · rintro ⟨_, s, _, rfl⟩
    simpa [utf8Bytes] using s.isValidUTF8
  · intro valid
    refine ⟨Initial.encode (String.ofByteArray _ valid), String.ofByteArray _ valid, Initial.decodes_encode _, ?_⟩
    simp [utf8Bytes]

end Silmaril.Proofs.Formats.Compression.Lossless.Codecs.Scsu
