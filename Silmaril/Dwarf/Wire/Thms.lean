module

public import Silmaril.Dwarf.Wire.Defs
import Silmaril.Proofs.Dwarf.Wire.Fields

/-! # Contracts for DWARF field readers -/

public section
namespace Silmaril.Dwarf.Wire

theorem take_truncated_iff (n : Nat) (c : Cursor) :
    take n c = .error .truncated ↔ c.limit < c.pos + n := by
  unfold take
  split <;> simp_all

theorem bytes_length (c : Cursor) : c.bytes.length = c.remaining := by
  simp [Cursor.bytes]

theorem take_iff (n : Nat) (c s rest : Cursor) :
    take n c = .ok (s, rest) ↔ Partition c s rest n :=
  Silmaril.Proofs.Dwarf.Wire.take_iff n c s rest

theorem encode_decode (e : Endian) (bs : List UInt8) :
    decode e bs < 256 ^ bs.length ∧ encode e bs.length (decode e bs) = bs :=
  Silmaril.Proofs.Dwarf.Wire.encode_decode e bs

theorem decode_encode (e : Endian) (n v : Nat) (hv : v < 256 ^ n) :
    decode e (encode e n v) = v :=
  Silmaril.Proofs.Dwarf.Wire.decode_encode e n v hv

theorem uint_iff (e : Endian) (n : Nat) (c : Cursor) (v : Nat) (rest : Cursor) :
    uint e n c = .ok (v, rest) ↔ Field e n c v rest :=
  Silmaril.Proofs.Dwarf.Wire.uint_iff e n c v rest

theorem resolve_iff (sections : Section → Option ByteArray) (off : Offset) (c : Cursor) :
    resolve sections off = .ok c ↔ sections off.sectionId = some c.data ∧
      c.pos = off.value ∧ c.limit = c.data.size ∧ c.pos < c.limit :=
  Silmaril.Proofs.Dwarf.Wire.resolve_iff sections off c

end Silmaril.Dwarf.Wire
end
