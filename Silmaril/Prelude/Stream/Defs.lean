module

public import Silmaril.Prelude.PackedNat.Defs

/-! # Infinite indexed bit and byte streams

`BitStream` is the canonical semantics: `get i` is the bit at zero-based logical position `i`.
Every raw wrapper stores its supplied function directly. A range read uses a half-open
`(start, count)` interval. Bit ranges are measured in bits, byte ranges in octets, and aligned
ranges in blocks of a given width. All widths are in bits. Block `i` starts at bit `width * i`.

Within a word or a bit range, the first logical bit is the MSB (`BitVec.getMsbD`). On octets
this is the logical order of `KBits.ofKBytes` and `Tokenization.Bitstream.octetsMSB`. An aligned
range gives its first block the lowest numeric position, as `PackedNat.join` and packed pages do
for their first half. The byte range is the width-eight case, in the numeric order of `KBytes.read`.
For example, bytes `0x81, 0x40` give a 16-bit range value `0x8140` and a two-byte range value
`0x4081`. `KBits.read` itself returns the padded octet layout of `KBits.Packed`, which places
partial final octets at the high end of the octet.

Raw `Nat` observations have separate `Bounded` predicates. Coherence additionally requires
all observations to describe the same indexed bits. Width-zero blocks and empty ranges have
canonical value zero. Expanding a fixed-width zero stream gives all false bits, and the
fixed-width equivalences require positive width. -/

@[expose] public section

namespace Silmaril.Streams

/-- A bit at each logical bit index. -/
@[ext] structure BitStream where
  get : Nat → Bool

/-- An octet at each byte index. -/
@[ext] structure ByteStream where
  get : Nat → UInt8

/-- A native 16-bit word at each word index. -/
structure UInt16Stream where
  get : Nat → UInt16

/-- A native 32-bit word at each word index. -/
structure UInt32Stream where
  get : Nat → UInt32

/-- A native 64-bit word at each word index. -/
structure UInt64Stream where
  get : Nat → UInt64

/-- A fixed-width word at each block index. -/
@[ext] structure BitVecStream (width : Nat) where
  get : Nat → BitVec width

/-- A raw unsigned observation for each bit width and block index. -/
@[ext] structure NatBlockStream where
  get : (width : Nat) → Nat → Nat

/-- A width-indexed word observation for each block index. -/
@[ext] structure BitVecBlockStream where
  get : (width : Nat) → Nat → BitVec width

/-- A raw numeric observation for each start bit and bit count. -/
@[ext] structure BitRangeStream where
  get : (start count : Nat) → Nat

/-- A raw numeric observation for each block width, start block, and block count. -/
@[ext] structure AlignedRangeStream where
  get : (width start count : Nat) → Nat

/-- A raw numeric observation for each start byte and byte count. -/
@[ext] structure ByteRangeStream where
  get : (start count : Nat) → Nat

/-- Each raw observation fits in its declared word width. -/
def NatBlockStream.Bounded (s : NatBlockStream) : Prop :=
  ∀ width i, s.get width i < 2 ^ width

/-- Each raw observation fits in its declared bit count. -/
def BitRangeStream.Bounded (s : BitRangeStream) : Prop :=
  ∀ start count, s.get start count < 2 ^ count

/-- Each raw observation fits in the total number of bits it spans. -/
def AlignedRangeStream.Bounded (s : AlignedRangeStream) : Prop :=
  ∀ width start count, s.get width start count < 2 ^ (width * count)

/-- Each raw observation fits in the total number of bits it spans. -/
def ByteRangeStream.Bounded (s : ByteRangeStream) : Prop :=
  ∀ start count, s.get start count < 2 ^ (8 * count)

/-- Refine unsigned observations to width-indexed words with the same numeric value. -/
def NatBlockStream.toBitVecBlocks (s : NatBlockStream) (h : s.Bounded) : BitVecBlockStream :=
  ⟨fun width i => BitVec.ofNatLT (s.get width i) (h width i)⟩

/-- A bounded observation of the bit interval. -/
def BitRangeStream.getPacked (s : BitRangeStream) (h : s.Bounded) (start count : Nat) :
    PackedNat count := ⟨s.get start count, h start count⟩

/-- A bounded observation of the aligned interval. -/
def AlignedRangeStream.getPacked (s : AlignedRangeStream) (h : s.Bounded) (width start count : Nat) :
    PackedNat (width * count) := ⟨s.get width start count, h width start count⟩

/-- A bounded observation of the byte interval. -/
def ByteRangeStream.getPacked (s : ByteRangeStream) (h : s.Bounded) (start count : Nat) :
    PackedNat (8 * count) := ⟨s.get start count, h start count⟩

/-- Read `width` consecutive bits from logical bit index `start`, MSB first. -/
def BitStream.readBlock (s : BitStream) (start : Nat) : (width : Nat) → BitVec width
  | 0 => 0#0
  | width + 1 => s.readBlock start width ++ BitVec.ofBool (s.get (start + width))

/-- Read `count` blocks starting at block `start`, with the first block in the low bits. -/
def BitStream.readAligned (s : BitStream) (width : Nat) : (start count : Nat) → Nat
  | _, 0 => 0
  | start, count + 1 => (s.readBlock (width * start) width).toNat +
      2 ^ width * s.readAligned width (start + 1) count

/-- Group into consecutive blocks of the specified width. -/
def BitStream.toBitVecs (s : BitStream) (width : Nat) : BitVecStream width :=
  ⟨fun i => s.readBlock (width * i) width⟩

/-- Expand fixed-width blocks into bits, MSB first in each block. -/
def BitVecStream.toBits {width : Nat} (s : BitVecStream width) : BitStream :=
  ⟨fun i => (s.get (i / width)).getMsbD (i % width)⟩

/-- View bytes as words of width eight. -/
def ByteStream.toBitVecs (s : ByteStream) : BitVecStream 8 := ⟨fun i => (s.get i).toBitVec⟩

/-- View words of width eight as bytes. -/
def BitVecStream.toBytes (s : BitVecStream 8) : ByteStream := ⟨fun i => ⟨s.get i⟩⟩

/-- Expand each byte to its eight bits, MSB first. -/
def ByteStream.toBits (s : ByteStream) : BitStream := s.toBitVecs.toBits

/-- Group eight consecutive bits per byte. -/
def BitStream.toBytes (s : BitStream) : ByteStream := (s.toBitVecs 8).toBytes

/-- View native 16-bit words as bit vectors. -/
def UInt16Stream.toBitVecs (s : UInt16Stream) : BitVecStream 16 := ⟨fun i => (s.get i).toBitVec⟩

/-- View native 32-bit words as bit vectors. -/
def UInt32Stream.toBitVecs (s : UInt32Stream) : BitVecStream 32 := ⟨fun i => (s.get i).toBitVec⟩

/-- View native 64-bit words as bit vectors. -/
def UInt64Stream.toBitVecs (s : UInt64Stream) : BitVecStream 64 := ⟨fun i => (s.get i).toBitVec⟩

/-- Observe the canonical bits at every width and block index. -/
def BitStream.toBitVecBlocks (s : BitStream) : BitVecBlockStream := ⟨fun w i => (s.toBitVecs w).get i⟩

/-- Forget the bounds of width-indexed bit vectors. -/
def BitVecBlockStream.toNatBlocks (s : BitVecBlockStream) : NatBlockStream :=
  ⟨fun width i => (s.get width i).toNat⟩

/-- Observe the canonical bits as unsigned words at every width and block index. -/
def BitStream.toNatBlocks (s : BitStream) : NatBlockStream := s.toBitVecBlocks.toNatBlocks

/-- Observe every bit interval as one MSB-first word. -/
def BitStream.toBitRanges (s : BitStream) : BitRangeStream :=
  ⟨fun start count => (s.readBlock start count).toNat⟩

/-- Observe every aligned interval, little-endian across blocks. -/
def BitStream.toAlignedRanges (s : BitStream) : AlignedRangeStream := ⟨s.readAligned⟩

/-- The octet specialization of an aligned range function. -/
def AlignedRangeStream.toByteRanges (s : AlignedRangeStream) : ByteRangeStream := ⟨s.get 8⟩

/-- Observe every byte interval as a little-endian natural number. -/
def BitStream.toByteRanges (s : BitStream) : ByteRangeStream := s.toAlignedRanges.toByteRanges

/-- Canonical indexed candidate obtained by observing one-bit blocks. -/
def BitVecBlockStream.toBits (s : BitVecBlockStream) : BitStream := (⟨s.get 1⟩ : BitVecStream 1).toBits

/-- Canonical indexed candidate obtained from the low bit of each one-bit observation. -/
def NatBlockStream.toBits (s : NatBlockStream) : BitStream := ⟨fun i => (s.get 1 i).testBit 0⟩

/-- Canonical indexed candidate obtained from one-bit intervals. -/
def BitRangeStream.toBits (s : BitRangeStream) : BitStream := ⟨fun i => (s.get i 1).testBit 0⟩

/-- Canonical indexed candidate obtained from singleton intervals of width one. -/
def AlignedRangeStream.toBits (s : AlignedRangeStream) : BitStream := ⟨fun i => (s.get 1 i 1).testBit 0⟩

/-- Canonical indexed candidate obtained from singleton byte intervals. -/
def ByteRangeStream.toBytes (s : ByteRangeStream) : ByteStream := ⟨fun i => UInt8.ofNat (s.get i 1)⟩

/-- The indexed bits of singleton byte intervals. -/
def ByteRangeStream.toBits (s : ByteRangeStream) : BitStream := s.toBytes.toBits

/-- All bit vector blocks describe the stream's one-bit observations. -/
def BitVecBlockStream.Coherent (s : BitVecBlockStream) : Prop :=
  ∀ width i j, j < width → (s.get width i).getMsbD j = s.toBits.get (width * i + j)

/-- The bits within each declared block width agree with the one-bit observations. -/
def NatBlockStream.Coherent (s : NatBlockStream) : Prop :=
  ∀ width i j, j < width → (s.get width i).testBit (width - 1 - j) = s.toBits.get (width * i + j)

/-- The bits within each declared interval agree with singleton bit intervals. -/
def BitRangeStream.Coherent (s : BitRangeStream) : Prop :=
  ∀ start count j, j < count → (s.get start count).testBit (count - 1 - j) = s.toBits.get (start + j)

/-- Each lane of each observation is the corresponding MSB-first word of the indexed bits. -/
def AlignedRangeStream.Coherent (s : AlignedRangeStream) : Prop :=
  ∀ width start count j, j < count →
    PackedNat.slice (s.get width start count) (width * j) width =
      (s.toBits.readBlock (width * (start + j)) width).toNat

/-- Each byte of each observation agrees with its singleton interval. -/
def ByteRangeStream.Coherent (s : ByteRangeStream) : Prop :=
  ∀ start count j, j < count → PackedNat.byte (s.get start count) j = s.toBytes.get (start + j)

end Silmaril.Streams
