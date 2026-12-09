module

public import Silmaril.Prelude.Stream.Operations.Finite.Defs
public import Silmaril.Prelude.Bits.Packed.Defs
import Silmaril.Prelude.Stream.Operations.Thms
import Silmaril.Prelude.Stream.Operations.Alignment.Thms
import Silmaril.Prelude.Stream.Finite.Bytes.Thms
import Silmaril.Prelude.Stream.Thms
import Init.Data.List.Nat.Range
import Init.Omega

public section

namespace Silmaril.Proofs.Prelude.Stream.Operations.Finite

open Silmaril.Streams
open Silmaril.KBits.Packed (octetBits)

theorem toList_toFiniteValid (s : Indexed Bool) : s.toFiniteValid.toList = s.toList := by
  change s.toFiniteValid.toIndexed.toList = _
  apply List.ext_getElem?
  intro i
  simp only [Indexed.getElem?_toList, FiniteValid.toIndexed, Indexed.toFiniteValid,
    FiniteRaw.toIndexed, Indexed.get?, Indexed.getD]
  by_cases h : i < s.length <;> simp [h]

theorem toBytes_toByteAligned (s : Indexed UInt8) : s.toByteAligned.toBytes = s.toList := by
  change s.toByteAligned.toIndexed.toList = _
  have h : (s.toByteAligned.toIndexed).length = s.length := by
    change 8 * s.length / 8 = s.length
    omega
  have hget : s.toByteAligned.toIndexed.get = s.getD :=
    congrArg ByteStream.get (ByteStream.toBytes_toBits ⟨s.getD⟩)
  apply List.ext_getElem?
  intro i
  simp only [Indexed.getElem?_toList, Indexed.get?, h, hget]
  by_cases hi : i < s.length
  · simp [hi, Indexed.getD_of_lt_length s hi]
  · simp [hi]

theorem alignedView_toList (s : ByteAlignedView) : s.toIndexed.toList = s.toBytes := by
  change s.toIndexed.toList = s.normalize.toIndexed.toList
  have hn : s.normalize.val.bitLength = s.val.bitLength := s.val.toRaw.normalize_bitLength
  have hlen : s.toIndexed.length = s.normalize.toIndexed.length := by
    change s.val.bitLength / 8 = s.normalize.val.bitLength / 8
    rw [hn]
  apply List.ext_getElem (by simpa only [Indexed.length_toList] using hlen)
  intro i hi hj
  simp only [Indexed.toList, List.getElem_ofFn]
  change s.val.stream.get i = s.normalize.val.bits.toBytes.get i
  apply UInt8.toBitVec_inj.1
  apply BitVec.eq_of_getMsbD_eq
  intro j hj'
  have hi' : i < s.val.bitLength / 8 := by simpa only [Indexed.length_toList, ByteAlignedView.toIndexed] using hi
  have hpos : 8 * i + j < s.val.bitLength := by omega
  have hb : s.normalize.val.bits.get (8 * i + j) = s.val.toRaw.bits.get (8 * i + j) := by
    have h := congrArg (fun xs : List Bool => xs[8 * i + j]?)
      (FiniteRaw.toList_normalize s.val.toRaw)
    change s.normalize.val.toIndexed.toList[8 * i + j]? = s.val.toRaw.toIndexed.toList[8 * i + j]? at h
    simp [Indexed.getElem?_toList, Indexed.get?, FiniteValid.toIndexed, FiniteRaw.toIndexed,
      hn, hpos, show 8 * i + j < s.val.toRaw.bitLength from hpos] at h
    exact h
  have hraw : s.val.toRaw.bits.toBytes = s.val.stream := s.val.coherent
  have hj8 : j < 8 := hj'
  simp only [BitVec.getMsbD, hj8, decide_true, Bool.true_and, BitVec.getLsbD]
  change (s.val.stream.get i).toNat.testBit (7 - j) =
    (s.normalize.val.bits.toBytes.get i).toNat.testBit (7 - j)
  rw [s.normalize.val.bits.testBit_toBytes i j hj8, hb, ← hraw,
    s.val.toRaw.bits.testBit_toBytes i j hj8]

private theorem getElem?_octetBits (b : UInt8) (k : Nat) (hk : k < 8) :
    (octetBits b)[k]? = some (b.toNat.testBit (7 - k)) := by
  simp [octetBits, Silmaril.KBits.Packed.toList, Silmaril.KBits.Packed.pbit,
    Silmaril.KBits.Packed.pos, Nat.div_eq_of_lt hk, Nat.mod_eq_of_lt hk, hk]

private theorem getElem?_flatMap_bits (xs : List UInt8) (j k : Nat) (hj : j < xs.length)
    (hk : k < 8) :
    (xs.flatMap octetBits)[8 * j + k]? = some (xs[j].toNat.testBit (7 - k)) := by
  induction xs generalizing j with
  | nil => simp at hj
  | cons b bs ih =>
    cases j with
    | zero =>
      rw [List.flatMap_cons, Nat.mul_zero, Nat.zero_add, List.getElem?_append_left hk]
      exact getElem?_octetBits b k hk
    | succ j =>
      have hj' : j < bs.length := by simpa using hj
      rw [List.flatMap_cons, List.getElem?_append_right (by change 8 ≤ 8 * (j + 1) + k; omega)]
      have hsub : 8 * (j + 1) + k - (octetBits b).length = 8 * j + k := by
        change 8 * (j + 1) + k - 8 = 8 * j + k
        omega
      rw [hsub, ih j hj']
      rfl

theorem bits_toBytes (s : ByteAligned) : s.val.toList = s.toBytes.flatMap octetBits := by
  have hbits : s.val.bitLength = 8 * s.byteLength := s.bitLength_eq
  apply List.ext_getElem?
  intro i
  by_cases hi : i < s.val.bitLength
  · have hind : i / 8 < s.byteLength := by omega
    have hrem : i % 8 < 8 := Nat.mod_lt _ (by decide)
    have hi' : i / 8 < s.toBytes.length := by simpa using hind
    have hs : 8 * (i / 8) + i % 8 = i := by omega
    have hget := getElem?_flatMap_bits s.toBytes (i / 8) (i % 8) hi' hrem
    rw [hs, s.getElem_toBytes _ hi'] at hget
    change s.val.toIndexed.toList[i]? = _
    rw [hget, Indexed.getElem?_toList]
    change (if i < s.val.bitLength then some (s.val.bits.get i) else none) = _
    rw [ite_eq_left hi, s.val.bits.testBit_toBytes (i / 8) (i % 8) hrem, hs]
  · rw [List.getElem?_eq_none (by simpa using Nat.le_of_not_gt hi),
      List.getElem?_eq_none (by simpa only [ListOps.length_bits, ByteAligned.length_toBytes, ← hbits] using Nat.le_of_not_gt hi)]

end Silmaril.Proofs.Prelude.Stream.Operations.Finite
