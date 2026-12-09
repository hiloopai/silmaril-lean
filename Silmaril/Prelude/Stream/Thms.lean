module

public import Silmaril.Prelude.Stream.Defs
public import Mathlib.Logic.Equiv.Defs
import Silmaril.Proofs.Prelude.Stream.Basic
import Init.Data.BitVec.Lemmas
import Init.Data.UInt.Lemmas

/-! # Laws of infinite indexed streams

The indexing laws specify each canonical observation. Bounds govern the numeric extent of
raw observations, and coherence governs their content. Together they characterize exactly
the numeric observations reconstructed from singleton reads. -/

@[expose] public section

namespace Silmaril.Streams

/-! ## Indexed semantics and infinite equivalences -/

/-- A logical bit of a word read is the corresponding indexed stream bit. -/
theorem BitStream.getMsbD_readBlock (s : BitStream) (start width j : Nat) (hj : j < width) :
    (s.readBlock start width).getMsbD j = s.get (start + j) :=
  Proofs.Prelude.Stream.getMsbD_readBlock s start width j hj

/-- Expansion reads the specified MSB-relative bit of a fixed-width block. -/
theorem BitVecStream.get_toBits_block {width : Nat} (s : BitVecStream width) (i j : Nat) (hj : j < width) :
    s.toBits.get (width * i + j) = (s.get i).getMsbD j :=
  Proofs.Prelude.Stream.get_toBits_block s i j hj

/-- The grouped word contains the indexed bits at that block. -/
theorem BitStream.getMsbD_toBitVecs (s : BitStream) (width i j : Nat) (hj : j < width) :
    ((s.toBitVecs width).get i).getMsbD j = s.get (width * i + j) :=
  s.getMsbD_readBlock _ _ _ hj

/-- The grouped byte contains its eight indexed bits, most significant first. -/
theorem BitStream.testBit_toBytes (s : BitStream) (i j : Nat) (hj : j < 8) :
    ((s.toBytes.get i).toNat).testBit (7 - j) = s.get (8 * i + j) := by
  change ((s.toBitVecs 8).get i).toNat.testBit (7 - j) = _
  simpa [BitVec.getMsbD, BitVec.getLsbD, hj] using s.getMsbD_toBitVecs 8 i j hj

/-- Expansion reads the specified MSB-relative bit of a byte. -/
theorem ByteStream.get_toBits_byte (s : ByteStream) (i j : Nat) (hj : j < 8) :
    s.toBits.get (8 * i + j) = (s.get i).toNat.testBit (7 - j) := by
  change s.toBitVecs.toBits.get (8 * i + j) = (s.toBitVecs.get i).toNat.testBit (7 - j)
  simpa [BitVec.getMsbD, BitVec.getLsbD, hj] using s.toBitVecs.get_toBits_block i j hj

/-- Expanding positive-width blocks recovers every bit. -/
@[simp] theorem BitStream.toBits_toBitVecs (s : BitStream) {width : Nat} (hw : 0 < width) :
    (s.toBitVecs width).toBits = s :=
  Proofs.Prelude.Stream.toBits_toBitVecs s hw

/-- Regrouping expanded blocks recovers the fixed-width stream, including width zero. -/
@[simp] theorem BitVecStream.toBitVecs_toBits {width : Nat} (s : BitVecStream width) :
    s.toBits.toBitVecs width = s :=
  Proofs.Prelude.Stream.toBitVecs_toBits s

/-- At width zero there are no bits to expand. -/
@[simp] theorem BitVecStream.get_toBits_zero (s : BitVecStream 0) (i : Nat) :
    s.toBits.get i = false :=
  BitVec.getMsbD_zero_length (i := i % 0) (s.get (i / 0))

/-- The bytes of expanded bytes are the original bytes. -/
@[simp] theorem ByteStream.toBytes_toBits (s : ByteStream) : s.toBits.toBytes = s :=
  congrArg BitVecStream.toBytes s.toBitVecs.toBitVecs_toBits

/-- Expanding grouped bytes recovers the original bits. -/
@[simp] theorem BitStream.toBits_toBytes (s : BitStream) : s.toBytes.toBits = s :=
  s.toBits_toBitVecs (by decide)

/-- Group and expand infinitely many fixed-width blocks. -/
def BitStream.equivBitVecs (width : Nat) (hw : 0 < width) : BitStream ≃ BitVecStream width where
  toFun s := s.toBitVecs width
  invFun := BitVecStream.toBits
  left_inv s := s.toBits_toBitVecs hw
  right_inv := BitVecStream.toBitVecs_toBits

/-- Group and expand infinitely many bytes, MSB first per byte. -/
def BitStream.equivBytes : BitStream ≃ ByteStream where
  toFun := BitStream.toBytes
  invFun := ByteStream.toBits
  left_inv := BitStream.toBits_toBytes
  right_inv := ByteStream.toBytes_toBits

/-- Reblock an infinite byte stream through its canonical indexed bits. -/
def ByteStream.equivBitVecs (width : Nat) (hw : 0 < width) : ByteStream ≃ BitVecStream width :=
  BitStream.equivBytes.symm.trans (BitStream.equivBitVecs width hw)

/-! ## Numeric bounds and pointwise observations -/

/-- Width zero forces the raw unsigned value to zero. -/
theorem NatBlockStream.get_zero_of_bounded (s : NatBlockStream) (h : s.Bounded) (i : Nat) :
    s.get 0 i = 0 := Nat.lt_one_iff.mp (h 0 i)

/-- An empty bit interval has value zero. -/
theorem BitRangeStream.get_empty_of_bounded (s : BitRangeStream) (h : s.Bounded) (start : Nat) :
    s.get start 0 = 0 := Nat.lt_one_iff.mp (h start 0)

/-- A range of width-zero blocks has value zero for every count. -/
theorem AlignedRangeStream.get_zero_of_bounded (s : AlignedRangeStream) (h : s.Bounded) (start count : Nat) :
    s.get 0 start count = 0 := Nat.lt_one_iff.mp (by simpa using h 0 start count)

/-- An empty aligned interval has value zero at every width. -/
theorem AlignedRangeStream.get_empty_of_bounded (s : AlignedRangeStream) (h : s.Bounded) (width start : Nat) :
    s.get width start 0 = 0 := Nat.lt_one_iff.mp (by simpa using h width start 0)

/-- An empty byte interval has value zero. -/
theorem ByteRangeStream.get_empty_of_bounded (s : ByteRangeStream) (h : s.Bounded) (start : Nat) :
    s.get start 0 = 0 := Nat.lt_one_iff.mp (h start 0)

/-- Bounded refinement retains the exact raw values. -/
@[simp] theorem NatBlockStream.toNatBlocks_toBitVecBlocks (s : NatBlockStream) (h : s.Bounded) :
    (s.toBitVecBlocks h).toNatBlocks = s := by cases s; rfl

/-- Canonical unsigned blocks satisfy their declared bounds. -/
theorem BitStream.toNatBlocks_bounded (s : BitStream) : s.toNatBlocks.Bounded :=
  fun width i => ((s.toBitVecs width).get i).isLt

/-- Canonical bit intervals satisfy their declared bounds. -/
theorem BitStream.toBitRanges_bounded (s : BitStream) : s.toBitRanges.Bounded :=
  fun start count => (s.readBlock start count).isLt

/-- An aligned read fits in `width * count` bits. -/
theorem BitStream.readAligned_lt (s : BitStream) (width start count : Nat) :
    s.readAligned width start count < 2 ^ (width * count) :=
  Proofs.Prelude.Stream.readAligned_lt s width start count

/-- Canonical aligned intervals satisfy their declared bounds. -/
theorem BitStream.toAlignedRanges_bounded (s : BitStream) : s.toAlignedRanges.Bounded := s.readAligned_lt

/-- Canonical byte intervals satisfy their declared bounds. -/
theorem BitStream.toByteRanges_bounded (s : BitStream) : s.toByteRanges.Bounded := s.readAligned_lt 8

/-- Bit significance in the raw numeric view of a canonical bit interval. -/
theorem BitStream.testBit_toBitRanges (s : BitStream) (start count j : Nat) (hj : j < count) :
    (s.toBitRanges.get start count).testBit (count - 1 - j) = s.get (start + j) := by
  change (s.readBlock start count).toNat.testBit (count - 1 - j) = _
  simpa [BitVec.getMsbD, BitVec.getLsbD, hj] using s.getMsbD_readBlock start count j hj

/-- Bit significance in the raw numeric view of a canonical unsigned block. -/
theorem BitStream.testBit_toNatBlocks (s : BitStream) (width i j : Nat) (hj : j < width) :
    (s.toNatBlocks.get width i).testBit (width - 1 - j) = s.get (width * i + j) :=
  s.testBit_toBitRanges (width * i) width j hj

/-- An aligned range is little-endian in its blocks. -/
theorem BitStream.slice_readAligned (s : BitStream) (width start count j : Nat) (hj : j < count) :
    PackedNat.slice (s.readAligned width start count) (width * j) width =
      (s.readBlock (width * (start + j)) width).toNat :=
  Proofs.Prelude.Stream.slice_readAligned s width start count j hj

/-- A byte range is little-endian in its bytes. -/
theorem BitStream.byte_toByteRanges (s : BitStream) (start count j : Nat) (hj : j < count) :
    PackedNat.byte (s.toByteRanges.get start count) j = s.toBytes.get (start + j) :=
  Proofs.Prelude.Stream.byte_readAligned s start count j hj

/-! ## Reconstruction and coherence -/

/-- Singleton word reads recover every bit of the canonical stream. -/
@[simp] theorem BitStream.toBits_toBitVecBlocks (s : BitStream) : s.toBitVecBlocks.toBits = s :=
  s.toBits_toBitVecs (by decide)

/-- Singleton unsigned reads recover every bit of the canonical stream. -/
@[simp] theorem BitStream.toBits_toNatBlocks (s : BitStream) : s.toNatBlocks.toBits = s := by
  apply BitStream.ext
  funext i
  change (s.toNatBlocks.get 1 i).testBit 0 = s.get i
  simpa only [Nat.one_mul, Nat.add_zero] using s.testBit_toNatBlocks 1 i 0 (by decide)

/-- Singleton bit intervals recover every bit of the canonical stream. -/
@[simp] theorem BitStream.toBits_toBitRanges (s : BitStream) : s.toBitRanges.toBits = s := by
  apply BitStream.ext
  funext i
  change (s.toBitRanges.get i 1).testBit 0 = s.get i
  simpa only [Nat.add_zero] using s.testBit_toBitRanges i 1 0 (by decide)

/-- Singleton aligned intervals of width one recover every bit of the canonical stream. -/
@[simp] theorem BitStream.toBits_toAlignedRanges (s : BitStream) : s.toAlignedRanges.toBits = s :=
  Proofs.Prelude.Stream.toBits_toAlignedRanges s

/-- Singleton byte intervals recover every byte grouped from the canonical stream. -/
@[simp] theorem BitStream.toBytes_toByteRanges (s : BitStream) : s.toByteRanges.toBytes = s.toBytes :=
  Proofs.Prelude.Stream.toBytes_toByteRanges s

/-- Singleton byte intervals recover every bit after expansion. -/
@[simp] theorem BitStream.toBits_toByteRanges (s : BitStream) : s.toByteRanges.toBits = s := by
  change s.toByteRanges.toBytes.toBits = s
  rw [s.toBytes_toByteRanges, s.toBits_toBytes]

/-- Dependent words grouped from indexed bits satisfy block coherence. -/
theorem BitStream.toBitVecBlocks_coherent (s : BitStream) : s.toBitVecBlocks.Coherent := by
  intro width i j hj
  rw [s.toBits_toBitVecBlocks]
  exact s.getMsbD_toBitVecs width i j hj

/-- Unsigned words grouped from indexed bits satisfy block coherence. -/
theorem BitStream.toNatBlocks_coherent (s : BitStream) : s.toNatBlocks.Coherent := by
  intro width i j hj
  rw [s.toBits_toNatBlocks]
  exact s.testBit_toNatBlocks width i j hj

/-- Bit intervals read from indexed bits satisfy bit range coherence. -/
theorem BitStream.toBitRanges_coherent (s : BitStream) : s.toBitRanges.Coherent := by
  intro start count j hj
  rw [s.toBits_toBitRanges]
  exact s.testBit_toBitRanges start count j hj

/-- Aligned intervals read from indexed bits satisfy aligned range coherence. -/
theorem BitStream.toAlignedRanges_coherent (s : BitStream) : s.toAlignedRanges.Coherent := by
  intro width start count j hj
  rw [s.toBits_toAlignedRanges]
  exact s.slice_readAligned width start count j hj

/-- Byte intervals read from indexed bits satisfy byte range coherence. -/
theorem BitStream.toByteRanges_coherent (s : BitStream) : s.toByteRanges.Coherent := by
  intro start count j hj
  rw [s.toBytes_toByteRanges]
  exact s.byte_toByteRanges start count j hj

/-- Coherence characterizes the dependent vector functions reconstructed from their bits. -/
theorem BitVecBlockStream.reconstruct_iff (s : BitVecBlockStream) :
    s.toBits.toBitVecBlocks = s ↔ s.Coherent :=
  ⟨fun h => h ▸ s.toBits.toBitVecBlocks_coherent, Proofs.Prelude.Stream.bitVecBlocks_reconstruct s⟩

/-- Bounds and coherence characterize the unsigned functions reconstructed from their bits. -/
theorem NatBlockStream.reconstruct_iff (s : NatBlockStream) :
    s.toBits.toNatBlocks = s ↔ s.Bounded ∧ s.Coherent :=
  ⟨fun h => h ▸ ⟨s.toBits.toNatBlocks_bounded, s.toBits.toNatBlocks_coherent⟩,
    fun ⟨hb, hc⟩ => Proofs.Prelude.Stream.natBlocks_reconstruct s hb hc⟩

/-- Bounds and coherence characterize the bit intervals reconstructed from their bits. -/
theorem BitRangeStream.reconstruct_iff (s : BitRangeStream) :
    s.toBits.toBitRanges = s ↔ s.Bounded ∧ s.Coherent :=
  ⟨fun h => h ▸ ⟨s.toBits.toBitRanges_bounded, s.toBits.toBitRanges_coherent⟩,
    fun ⟨hb, hc⟩ => Proofs.Prelude.Stream.bitRanges_reconstruct s hb hc⟩

/-- Bounds and coherence characterize the aligned intervals reconstructed from their bits. -/
theorem AlignedRangeStream.reconstruct_iff (s : AlignedRangeStream) :
    s.toBits.toAlignedRanges = s ↔ s.Bounded ∧ s.Coherent :=
  ⟨fun h => h ▸ ⟨s.toBits.toAlignedRanges_bounded, s.toBits.toAlignedRanges_coherent⟩,
    fun ⟨hb, hc⟩ => Proofs.Prelude.Stream.alignedRanges_reconstruct s hb hc⟩

/-- Bounds and coherence characterize the byte intervals reconstructed from their bits. -/
theorem ByteRangeStream.reconstruct_iff (s : ByteRangeStream) :
    s.toBits.toByteRanges = s ↔ s.Bounded ∧ s.Coherent :=
  ⟨fun h => h ▸ ⟨s.toBits.toByteRanges_bounded, s.toBits.toByteRanges_coherent⟩,
    fun ⟨hb, hc⟩ => Proofs.Prelude.Stream.byteRanges_reconstruct s hb hc⟩

end Silmaril.Streams
