module

public import Silmaril.Formats.Compression.Lossless.Total.Defs
public import Silmaril.Formats.Compression.Scsu.Initial.Thms

/-! # SCSU as lossless codes

Adapters to the initial-state single-byte SCSU slice
(`Silmaril.Formats.Compression.Scsu.Initial`; UTS #6 revision 4).

- `string : TotalLossless String`: stored bytes relate to the string they
  decode to. It is lawful, because a stream denotes at most one string, and
  total, because the constructive encoder covers every string.
- `utf8 : Lossless Bytes`: the same code read on UTF-8 bytes. Stored bytes
  denote the UTF-8 encoding of the string they decode to. It is a **partial**
  byte codec: only valid UTF-8 has stored forms (`Thms.utf8_domain`), and
  invalid UTF-8 is outside the domain. -/

@[expose] public section

namespace Silmaril.Formats.Compression.Lossless.Codecs.Scsu

open Silmaril.Formats.Compression.Scsu

/-- The UTF-8 bytes of a string. -/
def utf8Bytes (s : String) : Bytes := s.toByteArray.data.toList

/-- SCSU on strings: lawful and total. -/
def string : TotalLossless String :=
  ⟨⟨fun stored s => Initial.Decodes stored s, fun hs ht => Initial.decodes_unique hs ht⟩,
    fun s => ⟨Initial.encode s, Initial.decodes_encode s⟩⟩

/-- SCSU as a partial byte codec on UTF-8 plaintexts. -/
def utf8 : Lossless Bytes :=
  ⟨fun stored p => ∃ s, Initial.Decodes stored s ∧ p = utf8Bytes s, by
    rintro x y stored ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩
    rw [Initial.decodes_unique hs ht]⟩

end Silmaril.Formats.Compression.Lossless.Codecs.Scsu
