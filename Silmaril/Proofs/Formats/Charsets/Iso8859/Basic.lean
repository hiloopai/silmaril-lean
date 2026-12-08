module

public import Silmaril.Formats.Charsets.Iso8859.Defs
import Silmaril.Formats.Charsets.Core.Thms

/-! Proofs of `Silmaril.Formats.Charsets.Iso8859.Thms`. -/

@[expose] public section

namespace Silmaril.Proofs.Formats.Charsets.Iso8859

open Silmaril.Formats.Charsets Silmaril.Formats.Charsets.Iso8859

theorem decodeByte_of_lt (p : Part) {b : UInt8} (h : b < 0xA0) :
    decodeByte p b = some (Char.ofNat b.toNat) := by
  have hb : b.toNat < 0xA0 := h
  have hv : b.toNat.isValidChar := Or.inl (by omega)
  unfold decodeByte
  rw [SingleByte.decodeByte_eq_some_iff]
  have hs : b.toNat < (table p).codes.size := by simp [table]; omega
  simp only [SingleByte.codeAt, Array.getD, hs, ↓reduceDIte]
  simp [table, List.getElem_append_left (by simpa using hb : b.toNat < (List.range 0xA0).length),
    Char.ofNat, hv, Char.ofNatAux]

end Silmaril.Proofs.Formats.Charsets.Iso8859

end
