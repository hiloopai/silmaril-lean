module

public import Silmaril.Prelude.Stream.Defs
import Silmaril.Prelude.PackedNat.Thms
import Init.Data.BitVec.Lemmas
import Init.Data.UInt.Lemmas
import Init.Omega

public section

namespace Silmaril.Proofs.Prelude.Stream

open Silmaril.Streams

theorem getMsbD_readBlock (s : BitStream) (start width j : Nat) (hj : j < width) :
    (s.readBlock start width).getMsbD j = s.get (start + j) := by
  induction width with
  | zero => omega
  | succ width ih =>
    by_cases h : j < width
    · simpa [BitStream.readBlock, show ¬width ≤ j by omega] using ih h
    · have e : j = width := by omega
      subst j
      simp [BitStream.readBlock, BitVec.getMsbD_append]

theorem get_toBits_block {width : Nat} (s : BitVecStream width) (i j : Nat) (hj : j < width) :
    s.toBits.get (width * i + j) = (s.get i).getMsbD j := by
  have hw : 0 < width := by omega
  change (s.get ((width * i + j) / width)).getMsbD ((width * i + j) % width) = _
  rw [Nat.mul_add_div hw, Nat.div_eq_of_lt hj, Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]

theorem toBits_toBitVecs (s : BitStream) {width : Nat} (hw : 0 < width) :
    (s.toBitVecs width).toBits = s := by
  apply BitStream.ext
  funext i
  change (s.readBlock (width * (i / width)) width).getMsbD (i % width) = _
  rw [getMsbD_readBlock _ _ _ _ (Nat.mod_lt i hw), Nat.div_add_mod]

theorem toBitVecs_toBits {width : Nat} (s : BitVecStream width) : s.toBits.toBitVecs width = s := by
  apply BitVecStream.ext
  funext i
  apply BitVec.eq_of_getMsbD_eq
  intro j hj
  change (s.toBits.readBlock (width * i) width).getMsbD j = _
  rw [getMsbD_readBlock _ _ _ _ hj, get_toBits_block _ _ _ hj]

theorem readAligned_lt (s : BitStream) (width start count : Nat) :
    s.readAligned width start count < 2 ^ (width * count) := by
  induction count generalizing start with
  | zero => simp [BitStream.readAligned]
  | succ count ih =>
    rw [BitStream.readAligned, Nat.mul_succ, Nat.pow_add]
    have head := (s.readBlock (width * start) width).isLt
    have tail := Nat.mul_le_mul_left (2 ^ width) (Nat.succ_le_of_lt (ih (start + 1)))
    rw [Nat.mul_succ] at tail
    rw [Nat.mul_comm (2 ^ (width * count))]
    omega

private theorem slice_head (a b width : Nat) (ha : a < 2 ^ width) :
    PackedNat.slice (a + 2 ^ width * b) 0 width = a := by
  simp [PackedNat.slice_eq, Nat.mod_eq_of_lt ha]

private theorem slice_tail (a b width j : Nat) (ha : a < 2 ^ width) :
    PackedNat.slice (a + 2 ^ width * b) (width * (j + 1)) width =
      PackedNat.slice b (width * j) width := by
  rw [PackedNat.slice_eq, PackedNat.slice_eq, Nat.mul_succ, Nat.pow_add,
    Nat.mul_comm (2 ^ (width * j)), ← Nat.div_div_eq_div_mul,
    Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt ha, Nat.zero_add]

theorem slice_readAligned (s : BitStream) (width start count j : Nat) (hj : j < count) :
    PackedNat.slice (s.readAligned width start count) (width * j) width =
      (s.readBlock (width * (start + j)) width).toNat := by
  induction count generalizing start j with
  | zero => omega
  | succ count ih =>
    rw [BitStream.readAligned]
    have head := (s.readBlock (width * start) width).isLt
    cases j with
    | zero => simpa using slice_head _ _ _ head
    | succ j =>
      rw [slice_tail _ _ _ _ head, ih (start + 1) j (by omega)]
      rw [show start + 1 + j = start + (j + 1) by omega]

private theorem eq_of_msb {x y width : Nat} (hx : x < 2 ^ width) (hy : y < 2 ^ width)
    (h : ∀ j, j < width → x.testBit (width - 1 - j) = y.testBit (width - 1 - j)) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < width
  · simpa only [show width - 1 - (width - 1 - i) = i by omega] using h (width - 1 - i) (by omega)
  · have hpow : 2 ^ width ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx hpow),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hy hpow)]

private theorem eq_of_slices {x y width count : Nat} (hx : x < 2 ^ (width * count))
    (hy : y < 2 ^ (width * count))
    (h : ∀ j, j < count → PackedNat.slice x (width * j) width = PackedNat.slice y (width * j) width) :
    x = y := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < width * count
  · have hw : 0 < width := by
      cases width with
      | zero => simp at hi
      | succ width => exact Nat.succ_pos width
    have hj : i / width < count := (Nat.div_lt_iff_lt_mul hw).mpr (by simpa [Nat.mul_comm] using hi)
    have hbit := congrArg (fun n : Nat => n.testBit (i % width)) (h (i / width) hj)
    simpa [PackedNat.testBit_slice, Nat.mod_lt _ hw, Nat.div_add_mod] using hbit
  · have hpow : 2 ^ (width * count) ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx hpow),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hy hpow)]

theorem bitVecBlocks_reconstruct (s : BitVecBlockStream) (h : s.Coherent) :
    s.toBits.toBitVecBlocks = s := by
  apply BitVecBlockStream.ext
  funext width i
  apply BitVec.eq_of_getMsbD_eq
  intro j hj
  change (s.toBits.readBlock (width * i) width).getMsbD j = _
  rw [getMsbD_readBlock _ _ _ _ hj, h width i j hj]

theorem natBlocks_reconstruct (s : NatBlockStream) (hb : s.Bounded) (h : s.Coherent) :
    s.toBits.toNatBlocks = s := by
  apply NatBlockStream.ext
  funext width i
  change (s.toBits.readBlock (width * i) width).toNat = _
  apply eq_of_msb (s.toBits.readBlock (width * i) width).isLt (hb width i)
  intro j hj
  rw [h width i j hj]
  simpa [BitVec.getMsbD, BitVec.getLsbD, hj] using getMsbD_readBlock s.toBits (width * i) width j hj

theorem bitRanges_reconstruct (s : BitRangeStream) (hb : s.Bounded) (h : s.Coherent) :
    s.toBits.toBitRanges = s := by
  apply BitRangeStream.ext
  funext start count
  change (s.toBits.readBlock start count).toNat = _
  apply eq_of_msb (s.toBits.readBlock start count).isLt (hb start count)
  intro j hj
  rw [h start count j hj]
  simpa [BitVec.getMsbD, BitVec.getLsbD, hj] using getMsbD_readBlock s.toBits start count j hj

theorem alignedRanges_reconstruct (s : AlignedRangeStream) (hb : s.Bounded) (h : s.Coherent) :
    s.toBits.toAlignedRanges = s := by
  apply AlignedRangeStream.ext
  funext width start count
  change s.toBits.readAligned width start count = _
  apply eq_of_slices (readAligned_lt _ _ _ _) (hb width start count)
  intro j hj
  rw [slice_readAligned _ _ _ _ _ hj, h width start count j hj]

theorem byte_readAligned (s : BitStream) (start count j : Nat) (hj : j < count) :
    PackedNat.byte (s.readAligned 8 start count) j = s.toBytes.get (start + j) := by
  apply UInt8.toNat_inj.mp
  rw [PackedNat.toNat_byte_eq_slice, slice_readAligned _ _ _ _ _ hj]
  rfl

theorem toBits_toAlignedRanges (s : BitStream) : s.toAlignedRanges.toBits = s := by
  apply BitStream.ext
  funext i
  change (s.readAligned 1 i 1).testBit 0 = _
  simpa [BitStream.readAligned, BitVec.getMsbD, BitVec.getLsbD] using
    getMsbD_readBlock s i 1 0 (by decide)

theorem toBytes_toByteRanges (s : BitStream) : s.toByteRanges.toBytes = s.toBytes := by
  apply ByteStream.ext
  funext i
  change UInt8.ofNat (s.readAligned 8 i 1) = s.toBytes.get i
  have h : s.readAligned 8 i 1 = (s.toBytes.get i).toNat := by
    rw [BitStream.readAligned, BitStream.readAligned, Nat.mul_zero, Nat.add_zero]
    rfl
  rw [h, UInt8.ofNat_toNat]

theorem byteRanges_reconstruct (s : ByteRangeStream) (hb : s.Bounded) (h : s.Coherent) :
    s.toBits.toByteRanges = s := by
  apply ByteRangeStream.ext
  funext start count
  change s.toBits.readAligned 8 start count = _
  apply eq_of_slices (readAligned_lt _ _ _ _) (hb start count)
  intro j hj
  rw [← PackedNat.toNat_byte_eq_slice, ← PackedNat.toNat_byte_eq_slice,
    byte_readAligned _ _ _ _ hj, h start count j hj]
  have e := congrArg (fun r : BitVecStream 8 => r.toBytes.get (start + j))
    (toBitVecs_toBits s.toBytes.toBitVecs)
  exact congrArg UInt8.toNat e

end Silmaril.Proofs.Prelude.Stream
