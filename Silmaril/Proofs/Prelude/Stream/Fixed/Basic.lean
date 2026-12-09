module

public import Silmaril.Prelude.Stream.Fixed.Defs
import Silmaril.Prelude.Stream.Thms
import Silmaril.Prelude.Stream.Operations.Finite.Thms
import Silmaril.Prelude.Stream.Operations.Thms
public import Silmaril.Prelude.PackedNat.Bytes.Thms
import Init.Data.BitVec.Lemmas
import Init.Omega

public section

namespace Silmaril.Proofs.Prelude.Stream.Fixed

open Silmaril.Streams

theorem toBitVec_ofBitVec {width : Nat} (x : BitVec width) :
    (FixedBits.ofBitVec x).toBitVec = x := by
  apply BitVec.eq_of_getMsbD_eq
  intro i hi
  rw [FixedBits.toBitVec, BitStream.getMsbD_readBlock _ _ _ _ hi, Nat.zero_add]
  rfl

theorem ofBitVec_toBitVec {width : Nat} (s : FixedBits width) :
    FixedBits.ofBitVec s.toBitVec = s := by
  apply Subtype.ext
  apply FiniteValid.ext_prefix s.property.symm
  intro i hi
  change i < width at hi
  change s.toBitVec.getMsbD i = s.val.bits.get i
  rw [FixedBits.toBitVec, BitStream.getMsbD_readBlock _ _ _ _ hi, Nat.zero_add]

theorem toBitVec_cat {m n : Nat} (s : FixedBits m) (t : FixedBits n) :
    (s.cat t).toBitVec = s.toBitVec ++ t.toBitVec := by
  apply BitVec.eq_of_getMsbD_eq
  intro i hi
  rw [BitVec.getMsbD_append, FixedBits.toBitVec, BitStream.getMsbD_readBlock _ _ _ _ hi,
    Nat.zero_add]
  change ((s.val.toIndexed.cat t.val.toIndexed).getD i) = _
  rw [Indexed.getD_of_lt_length _ (by simpa [Indexed.cat, FiniteValid.toIndexed,
    FiniteRaw.toIndexed, s.property, t.property] using hi)]
  change (if i < s.val.bitLength then s.val.bits.get i else
    t.val.bits.get (i - s.val.bitLength)) = _
  rw [s.property]
  by_cases hm : i < m
  · rw [ite_eq_left hm, ite_eq_right (Nat.not_le_of_gt hm), FixedBits.toBitVec,
      BitStream.getMsbD_readBlock _ _ _ _ hm, Nat.zero_add]
  · have hn : i - m < n := by omega
    rw [ite_eq_right hm, ite_eq_left (Nat.le_of_not_gt hm), FixedBits.toBitVec,
      BitStream.getMsbD_readBlock _ _ _ _ hn, Nat.zero_add]

theorem toBitVec_slice {width : Nat} (s : FixedBits width) (start count : Nat)
    (h : start + count ≤ width) :
    (s.slice start count h).toBitVec = s.toBitVec.extractLsb' (width - (start + count)) count := by
  apply BitVec.eq_of_getMsbD_eq
  intro i hi
  have htotal : start + i < width := by omega
  have hlength : i < (s.val.toIndexed.slice start count).length := by
    change i < min count (s.val.bitLength - start)
    rw [s.property]
    omega
  have hoff : width - (start + count) + count - i ≤ width := by omega
  have hidx : width - (width - (start + count) + count - i) = start + i := by omega
  rw [BitVec.getMsbD_extractLsb', FixedBits.toBitVec, BitStream.getMsbD_readBlock _ _ _ _ hi,
    Nat.zero_add]
  change (s.val.toIndexed.slice start count).getD i = _
  rw [Indexed.getD_of_lt_length _ hlength]
  change s.val.bits.get (start + i) = _
  simp [hi, hoff, hidx, FixedBits.toBitVec, BitStream.getMsbD_readBlock _ _ _ _ htotal]

theorem toBytes_toByteAligned_ofPackedLE {bytes : Nat} (x : PackedNat (8 * bytes)) :
    (FixedBits.ofPackedLE x).toByteAligned.toBytes = x.toListLE := by
  change (Indexed.mk bytes x.getByte).toByteAligned.toBytes = _
  rw [Indexed.toBytes_toByteAligned]
  apply List.ext_getElem (by simp [Indexed.length_toList])
  intro i hi hj
  rw [PackedNat.getElem_toListLE]
  exact List.getElem_ofFn hi

theorem toListLE_toPackedLE {bytes : Nat} (s : FixedBits (8 * bytes)) :
    s.toPackedLE.toListLE = s.toByteAligned.toBytes := by
  have hlen : s.toByteAligned.byteLength = bytes := by
    change s.val.bitLength / 8 = bytes
    rw [s.property]
    omega
  apply List.ext_getElem (by simp [hlen])
  intro i hi hj
  have hib : i < bytes := by simpa [hlen] using hj
  rw [PackedNat.getElem_toListLE, ByteAligned.getElem_toBytes]
  simpa only [FixedBits.toPackedLE, PackedNat.getByte, ByteRangeStream.getPacked,
    FixedBits.toByteAligned, Nat.zero_add] using s.val.bits.byte_toByteRanges 0 bytes i hib

theorem ofPackedLE_toPackedLE {bytes : Nat} (s : FixedBits (8 * bytes)) :
    FixedBits.ofPackedLE s.toPackedLE = s := by
  have he := ByteAligned.listEquiv.injective
    ((toBytes_toByteAligned_ofPackedLE s.toPackedLE).trans (toListLE_toPackedLE s))
  exact Subtype.ext (congrArg (fun t : ByteAligned => t.val) he)

theorem toPackedLE_ofPackedLE {bytes : Nat} (x : PackedNat (8 * bytes)) :
    (FixedBits.ofPackedLE x).toPackedLE = x :=
  PackedNat.toListLE_injective (by omega)
    ((toListLE_toPackedLE (FixedBits.ofPackedLE x)).trans (toBytes_toByteAligned_ofPackedLE x))

theorem getByte_toPackedLE {bytes : Nat} (s : FixedBits (8 * bytes)) {i : Nat}
    (hi : i < bytes) : s.toPackedLE.getByte i = s.val.bits.toBytes.get i := by
  simpa only [FixedBits.toPackedLE, PackedNat.getByte, ByteRangeStream.getPacked, Nat.zero_add]
    using s.val.bits.byte_toByteRanges 0 bytes i hi

theorem get_ofPackedLE {bytes : Nat} (x : PackedNat (8 * bytes)) {i : Nat}
    (hi : i < bytes) (j : Nat) (hj : j < 8) :
    (FixedBits.ofPackedLE x).val.bits.get (8 * i + j) = (x.getByte i).toNat.testBit (7 - j) := by
  let source : Indexed UInt8 := ⟨bytes, x.getByte⟩
  change (ByteStream.mk source.getD).toBits.get (8 * i + j) = _
  rw [ByteStream.get_toBits_byte _ _ _ hj]
  change (source.getD i).toNat.testBit (7 - j) = _
  rw [Indexed.getD_of_lt_length source hi]

theorem getByte_word_reverse {bytes : Nat} (s : FixedBits (8 * bytes)) {i : Nat}
    (hi : i < bytes) :
    (PackedNat.ofBitVec s.toBitVec).getByte (bytes - 1 - i) = s.toPackedLE.getByte i := by
  rw [getByte_toPackedLE s hi]
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_getMsbD_eq
  intro j hj
  simp only [BitVec.getMsbD_eq_getLsbD, hj, decide_true, Bool.true_and, BitVec.getLsbD]
  change (PackedNat.byte s.toBitVec.toNat (bytes - 1 - i)).toNat.testBit (7 - j) =
    (s.val.bits.toBytes.get i).toNat.testBit (7 - j)
  rw [s.val.bits.testBit_toBytes i j hj]
  rw [PackedNat.toNat_byte_eq_slice, PackedNat.testBit_slice]
  simp only [show 7 - j < 8 by omega, decide_true, Bool.true_and]
  have hbit : 8 * (bytes - 1 - i) + (7 - j) = 8 * bytes - 1 - (8 * i + j) := by omega
  have hpos : 8 * i + j < 8 * bytes := by omega
  rw [hbit]
  calc
    s.toBitVec.toNat.testBit (8 * bytes - 1 - (8 * i + j)) =
        s.toBitVec.getMsbD (8 * i + j) := by simp [BitVec.getMsbD, BitVec.getLsbD, hpos]
    _ = s.val.bits.get (8 * i + j) := by
      rw [FixedBits.toBitVec, BitStream.getMsbD_readBlock _ _ _ _ hpos, Nat.zero_add]

end Silmaril.Proofs.Prelude.Stream.Fixed
