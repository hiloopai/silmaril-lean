module

public import Silmaril.Prelude.Stream.Operations.Finite.Defs
public import Silmaril.Prelude.PackedNat.Defs
import Silmaril.Prelude.Stream.Thms
import Init.Data.BitVec.Lemmas
import Init.Omega

/-! # Streams of exactly a fixed number of bits

A whole-word read is MSB first. A byte-aligned packed read puts the earliest
byte in the low lane, and still reads each byte most significant bit first.
-/

@[expose] public section

namespace Silmaril.Streams

/-- Finite streams with exactly `width` logical bits and a false tail. -/
abbrev FixedBits (width : Nat) := {s : FiniteValid // s.bitLength = width}

namespace FixedBits

variable {width bytes : Nat}

/-- Expand one word, starting at its most significant bit. -/
def ofBitVec (x : BitVec width) : FixedBits width :=
  ⟨⟨⟨⟨x.getMsbD⟩, width⟩, fun i hi => BitVec.getMsbD_of_ge x i hi⟩, rfl⟩

/-- Read the entire stream as a single MSB-first word. -/
def toBitVec (s : FixedBits width) : BitVec width :=
  s.val.bits.readBlock 0 width

/-- The byte-aligned view of a whole number of bytes. -/
def toByteAligned (s : FixedBits (8 * bytes)) : ByteAligned :=
  ⟨s.val, ⟨bytes, s.property⟩⟩

/-- Read all bytes as little-endian lanes, preserving the order within each lane. -/
def toPackedLE (s : FixedBits (8 * bytes)) : PackedNat (8 * bytes) :=
  s.val.bits.toByteRanges.getPacked (by exact BitStream.toByteRanges_bounded s.val.bits) 0 bytes

/-- Expand the low byte first and the MSB first within each byte. -/
def ofPackedLE (x : PackedNat (8 * bytes)) : FixedBits (8 * bytes) :=
  ⟨(Indexed.mk bytes x.getByte).toByteAligned.val, rfl⟩

/-- Concatenate in stream order. -/
def cat {m n : Nat} (s : FixedBits m) (t : FixedBits n) : FixedBits (m + n) :=
  ⟨s.val.cat t.val, by
    change s.val.bitLength + t.val.bitLength = m + n
    rw [s.property, t.property]⟩

/-- Read an in-bounds slice, with an exact result width. -/
def slice (s : FixedBits width) (start count : Nat) (h : start + count ≤ width) :
    FixedBits count :=
  ⟨s.val.slice start count, by
    change min count (s.val.bitLength - start) = count
    rw [s.property, Nat.min_eq_left (by omega)]⟩

end FixedBits
end Silmaril.Streams
