module

public import Silmaril.Prelude.Stream.Finite.Defs
import Silmaril.Prelude.Stream.Thms

/-! # Coherent finite stream views

A representation encodes a common bit source and can recover it. A finite view
pairs a representation value with a declared bit length. Its coherence law
requires the value to agree with the encoding of its decoded bit source.
-/

@[expose] public section

namespace Silmaril.Streams

/-- A stream representation with lossless recovery of its bit source. -/
structure StreamRepresentation (α : Type) where
  encode : BitStream → α
  decode : α → BitStream
  decode_encode : ∀ bits, decode (encode bits) = bits

namespace StreamRepresentation

def bit : StreamRepresentation BitStream := ⟨id, id, fun _ => rfl⟩

def byte : StreamRepresentation ByteStream :=
  ⟨BitStream.toBytes, ByteStream.toBits, by exact BitStream.toBits_toBytes⟩

/-- Fixed-width blocks recover bits when each block has at least one bit. -/
def bitVec (width : Nat) (h : 0 < width) : StreamRepresentation (BitVecStream width) :=
  ⟨(·.toBitVecs width), BitVecStream.toBits, by exact (·.toBits_toBitVecs h)⟩

def uint16 : StreamRepresentation UInt16Stream where
  encode s := ⟨fun i => UInt16.ofBitVec ((s.toBitVecs 16).get i)⟩
  decode s := s.toBitVecs.toBits
  decode_encode s := by exact s.toBits_toBitVecs (width := 16) (by decide)

def uint32 : StreamRepresentation UInt32Stream where
  encode s := ⟨fun i => UInt32.ofBitVec ((s.toBitVecs 32).get i)⟩
  decode s := s.toBitVecs.toBits
  decode_encode s := by exact s.toBits_toBitVecs (width := 32) (by decide)

def uint64 : StreamRepresentation UInt64Stream where
  encode s := ⟨fun i => UInt64.ofBitVec ((s.toBitVecs 64).get i)⟩
  decode s := s.toBitVecs.toBits
  decode_encode s := by exact s.toBits_toBitVecs (width := 64) (by decide)

def bitVecBlocks : StreamRepresentation BitVecBlockStream :=
  ⟨BitStream.toBitVecBlocks, BitVecBlockStream.toBits, by exact BitStream.toBits_toBitVecBlocks⟩

def natBlocks : StreamRepresentation NatBlockStream :=
  ⟨BitStream.toNatBlocks, NatBlockStream.toBits, by exact BitStream.toBits_toNatBlocks⟩

def bitRanges : StreamRepresentation BitRangeStream :=
  ⟨BitStream.toBitRanges, BitRangeStream.toBits, by exact BitStream.toBits_toBitRanges⟩

def alignedRanges : StreamRepresentation AlignedRangeStream :=
  ⟨BitStream.toAlignedRanges, AlignedRangeStream.toBits, by exact BitStream.toBits_toAlignedRanges⟩

def byteRanges : StreamRepresentation ByteRangeStream :=
  ⟨BitStream.toByteRanges, ByteRangeStream.toBits, by exact BitStream.toBits_toByteRanges⟩

end StreamRepresentation

/-- A coherent raw value with a declared length in bits. -/
structure FiniteView {α : Type} (rep : StreamRepresentation α) where
  stream : α
  bitLength : Nat
  coherent : rep.encode (rep.decode stream) = stream

namespace FiniteView

variable {α : Type} {rep : StreamRepresentation α}

/-- Encode the source without changing the declared bit length. -/
def ofRaw (rep : StreamRepresentation α) (s : FiniteRaw) : FiniteView rep where
  stream := rep.encode s.bits
  bitLength := s.bitLength
  coherent := congrArg rep.encode (rep.decode_encode s.bits)

/-- Recover the underlying raw bit source and its declared bit length. -/
def toRaw (s : FiniteView rep) : FiniteRaw := ⟨rep.decode s.stream, s.bitLength⟩

/-- The observed prefix in logical bit order. -/
def toList (s : FiniteView rep) : List Bool := s.toRaw.toList

/-- Observations agree when the declared lengths and all bits before EOF agree. -/
def prefixSetoid (rep : StreamRepresentation α) : Setoid (FiniteView rep) where
  r s t := s.toList = t.toList
  iseqv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩

end FiniteView

/-- Width-zero words have only the empty bit observation. -/
abbrev ZeroWidthView := BitVecStream 0

/-- The logical prefix of a width-zero view is empty. -/
def ZeroWidthView.toList (_ : ZeroWidthView) : List Bool := []

/-- Every width-zero stream gives the same bit observation. -/
def ZeroWidthView.prefixSetoid : Setoid ZeroWidthView where
  r s t := s.toList = t.toList
  iseqv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩

end Silmaril.Streams
