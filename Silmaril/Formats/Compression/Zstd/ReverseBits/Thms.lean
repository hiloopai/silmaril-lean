module

public import Silmaril.Formats.Compression.Zstd.ReverseBits.Defs
import Silmaril.Proofs.Formats.Compression.Zstd.ReverseBits.Complete
import Silmaril.Proofs.Formats.Compression.Zstd.ReverseBits.Contracts
import Silmaril.Proofs.Formats.Compression.Zstd.ReverseBits.Unique

public section

namespace Silmaril.Formats.Compression.Zstd.ReverseBits

/-- The cursor measures exactly the number of unread bits. -/
theorem bits_length (cursor : Cursor) : cursor.bits.length = cursor.remaining :=
  Proofs.Formats.Compression.Zstd.ReverseBits.bits_length cursor

theorem isEmpty_iff (cursor : Cursor) : cursor.isEmpty = true ↔ cursor.bits = [] :=
  Proofs.Formats.Compression.Zstd.ReverseBits.isEmpty_iff cursor

/-- Success identifies the highest set bit of the actual final byte. -/
theorem start_sound {input : List UInt8} {cursor : Cursor}
    (success : start input = some cursor) : StartWire input cursor :=
  Proofs.Formats.Compression.Zstd.ReverseBits.start_sound success

/-- A successful read consumes exactly the requested field, with the expected
    bit order, numeric range and remaining-width algebra. -/
theorem read_sound {width value : Nat} {cursor rest : Cursor}
    (success : read width cursor = some (value, rest)) :
    ∃ field, cursor.bits = field ++ rest.bits ∧ field.length = width ∧
      value = Bit.bitsToNatMSB field ∧ value < 2 ^ width ∧
      cursor.remaining = width + rest.remaining :=
  Proofs.Formats.Compression.Zstd.ReverseBits.read_sound success

/-- The end marker (highest set bit of the last byte) fixes the initial
cursor: the last byte, the marker position and the earlier bytes. -/
theorem StartWire.unique {input : List UInt8} {cursor cursor' : Cursor}
    (wire : StartWire input cursor) (wire' : StartWire input cursor') : cursor = cursor' :=
  Proofs.Formats.Compression.Zstd.ReverseBits.Unique.startWire_unique wire wire'

/-- The reader finds the end marker of the relation. -/
theorem start_complete {input : List UInt8} {cursor : Cursor} (wire : StartWire input cursor) :
    start input = some cursor :=
  Proofs.Formats.Compression.Zstd.ReverseBits.Complete.start_complete wire

/-- A field that is a prefix of the unread bits is read, leaving exactly the
rest. -/
theorem read_complete {cursor : Cursor} {field tail : List Bit}
    (bits : cursor.bits = field ++ tail) :
    ∃ rest, read field.length cursor = some (Bit.bitsToNatMSB field, rest) ∧ rest.bits = tail :=
  Proofs.Formats.Compression.Zstd.ReverseBits.Complete.read_complete bits

end Silmaril.Formats.Compression.Zstd.ReverseBits
