module

public import Silmaril.Formats.Compression.Scsu.Initial.Defs
import Silmaril.Proofs.Formats.Compression.Scsu.Initial

/-! Laws of the initial-state single-byte SCSU slice. The grammar agrees with
the computable decoder and is functional. UTF-16 code units determine the
string, so a stored stream denotes at most one string. The constructive
encoder covers every string. -/

public section

namespace Silmaril.Formats.Compression.Scsu.Initial

/-- The grammar is exactly the computable decoder. -/
theorem wire_iff (stored : List UInt8) (units : List Nat) : Wire stored units ↔ decodeUnits stored = some units := by
  apply Proofs.Formats.Compression.Scsu.Initial.wire_iff

/-- Stored bytes determine their code units. -/
theorem wire_functional {stored : List UInt8} {us vs : List Nat} (h : Wire stored us) (h' : Wire stored vs) :
    us = vs := by
  apply Proofs.Formats.Compression.Scsu.Initial.wire_functional <;> assumption

/-- UTF-16 code units determine the string. -/
theorem utf16_inj {s t : String} (h : utf16 s = utf16 t) : s = t := by
  apply Proofs.Formats.Compression.Scsu.Initial.utf16_inj; assumption

/-- A stored stream denotes at most one string. -/
theorem decodes_unique {stored : List UInt8} {s t : String} (hs : Decodes stored s) (ht : Decodes stored t) :
    s = t := by
  apply Proofs.Formats.Compression.Scsu.Initial.decodes_unique <;> assumption

/-- Every code unit of a string is below `0x10000`. -/
theorem charUnits_lt {c : Char} : ∀ u ∈ charUnits c, u < 0x10000 := by
  apply Proofs.Formats.Compression.Scsu.Initial.charUnits_lt

/-- The encoder's output decodes to the string. -/
theorem decodes_encode (s : String) : Decodes (encode s) s := by
  apply Proofs.Formats.Compression.Scsu.Initial.decodes_encode

end Silmaril.Formats.Compression.Scsu.Initial
