module

public import Silmaril.Prelude.Stream.Operations.Defs
public import Silmaril.Prelude.Bits.Packed.Defs
import Silmaril.Prelude.Stream.Operations.Thms
import Init.Data.List.Nat.TakeDrop
import Init.Data.List.Nat.Range
import Init.Data.Nat.Bitwise.Lemmas
import Init.Data.UInt.Lemmas
import Init.Omega

public section

namespace Silmaril.Proofs.Prelude.Stream.Operations.Alignment

open Silmaril.Streams
open Silmaril.KBits.Packed (octetBits)

theorem length_octetBits (b : UInt8) : (octetBits b).length = 8 := rfl

theorem length_bits (bs : List UInt8) : (bs.flatMap octetBits).length = 8 * bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp [List.flatMap_cons, List.length_append, length_octetBits, ih, Nat.mul_succ, Nat.add_comm]

theorem take_bits (bs : List UInt8) (count : Nat) :
    (bs.flatMap octetBits).take (8 * count) = (bs.take count).flatMap octetBits := by
  induction bs generalizing count with
  | nil => simp
  | cons b bs ih =>
    cases count with
    | zero => simp
    | succ n =>
      simp only [List.flatMap_cons, List.take_succ_cons]
      rw [show 8 * (n + 1) = (octetBits b).length + 8 * n by rw [length_octetBits]; omega,
        List.take_length_add_append, ih]

theorem drop_bits (bs : List UInt8) (count : Nat) :
    (bs.flatMap octetBits).drop (8 * count) = (bs.drop count).flatMap octetBits := by
  induction bs generalizing count with
  | nil => simp
  | cons b bs ih =>
    cases count with
    | zero => simp
    | succ n =>
      simp only [List.flatMap_cons, List.drop_succ_cons]
      rw [show 8 * (n + 1) = (octetBits b).length + 8 * n by rw [length_octetBits]; omega,
        List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
        Nat.add_sub_cancel_left, ih]

theorem slice_bits (bs : List UInt8) (start count : Nat) :
    ListOps.slice (bs.flatMap octetBits) (8 * start) (8 * count) =
      (ListOps.slice bs start count).flatMap octetBits := by
  rw [ListOps.slice, drop_bits, take_bits, ListOps.slice]

private theorem clippedCount_bits (length start count : Nat) :
    clippedCount (8 * length) (8 * start) (8 * count) = 8 * clippedCount length start count := by
  simp only [clippedCount, ← Nat.mul_sub_left_distrib, Nat.mul_min_mul_left]

theorem memcpy_bits (dst src : List UInt8) (dstStart srcStart count : Nat) :
    ListOps.memcpy (dst.flatMap octetBits) (8 * dstStart) (src.flatMap octetBits) (8 * srcStart)
      (8 * count) = (ListOps.memcpy dst dstStart src srcStart count).flatMap octetBits := by
  simp only [ListOps.memcpy, copyCount, length_bits, clippedCount_bits, take_bits, slice_bits,
    ← Nat.mul_add, drop_bits, List.flatMap_append]

private theorem flatMap_replicate (count : Nat) (b : UInt8) :
    (List.replicate count b).flatMap octetBits = (List.replicate count (octetBits b)).flatten := by
  induction count with
  | zero => rfl
  | succ n => simp [List.replicate_succ, *]

theorem memset_bits (dst : List UInt8) (start count : Nat) (b : UInt8) :
    (ListOps.memset dst start count b).flatMap octetBits =
      (dst.flatMap octetBits).take (8 * start) ++
        (List.replicate (clippedCount dst.length start count) (octetBits b)).flatten ++
        (dst.flatMap octetBits).drop (8 * (start + clippedCount dst.length start count)) := by
  simp only [ListOps.memset, List.flatMap_append, ← take_bits dst start,
    ← drop_bits dst (start + clippedCount dst.length start count), flatMap_replicate]

theorem splitLeftLength_bits {length : Nat} (h : 1 < length) :
    splitLeftLength (8 * length) = 8 * splitLeftLength length := by
  have hb : 1 < 8 * length := by omega
  rw [splitLeftLength_of_large hb, splitLeftLength_of_large h]
  unfold BinTree.leftLeaves
  have hne : length - 1 ≠ 0 := by omega
  obtain ⟨hl, hr⟩ := (Nat.log2_eq_iff hne).1 (rfl : (length - 1).log2 = _)
  have hpow : 2 ^ ((length - 1).log2 + 3) = 8 * 2 ^ (length - 1).log2 := by
    rw [Nat.pow_add, Nat.mul_comm]
  have hnext : 2 ^ ((length - 1).log2 + 3 + 1) = 8 * 2 ^ ((length - 1).log2 + 1) := by
    rw [show (length - 1).log2 + 3 + 1 = ((length - 1).log2 + 1) + 3 by omega,
      Nat.pow_add, Nat.mul_comm]
  have hlog : (8 * length - 1).log2 = (length - 1).log2 + 3 :=
    (Nat.log2_eq_iff (by omega)).2 ⟨by rw [hpow]; omega, by rw [hnext]; omega⟩
  rw [hlog, hpow]

theorem split_bits (bs : List UInt8) (h : 1 < bs.length) :
    ListOps.split (bs.flatMap octetBits) =
      ((ListOps.split bs).1.flatMap octetBits, (ListOps.split bs).2.flatMap octetBits) := by
  simp only [ListOps.split, length_bits, splitLeftLength_bits h, take_bits, drop_bits]

private def msbBits (width value : Nat) : List Bool :=
  (List.range width).reverse.map value.testBit

private theorem msbBits_mod (width value : Nat) :
    msbBits width (value % 2 ^ width) = msbBits width value := by
  apply List.map_congr_left
  intro i hi
  have h : i < width := List.mem_range.1 (List.mem_reverse.1 hi)
  simp [Nat.testBit_mod_two_pow, h]

private theorem msbBits_succ (width value : Nat) :
    msbBits (width + 1) value = value.testBit width :: msbBits width value := by
  simp [msbBits, List.range_succ, List.reverse_append]

private theorem compare_msbBits (width a b : Nat) (ha : a < 2 ^ width) (hb : b < 2 ^ width) :
    List.compareLex compare (msbBits width a) (msbBits width b) = compareOfLessAndEq a b := by
  induction width generalizing a b with
  | zero =>
    have : a = 0 ∧ b = 0 := by simp at ha hb; omega
    obtain ⟨rfl, rfl⟩ := this
    rfl
  | succ w ih =>
    rw [msbBits_succ, msbBits_succ, List.compareLex_cons_cons]
    by_cases ha' : a < 2 ^ w <;> by_cases hb' : b < 2 ^ w
    · simpa [Nat.testBit_lt_two_pow ha', Nat.testBit_lt_two_pow hb'] using ih a b ha' hb'
    · have hab : a < b := by omega
      simp [Nat.testBit_lt_two_pow ha', Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt
        (Nat.le_of_not_gt hb') hb, compareOfLessAndEq, hab]
      rfl
    · have hab : ¬a < b := by omega
      have hne : a ≠ b := by omega
      simp [Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (Nat.le_of_not_gt ha') ha,
        Nat.testBit_lt_two_pow hb', compareOfLessAndEq, hab, hne]
      rfl
    · have hp := Nat.two_pow_pos w
      have ha'' : a - 2 ^ w < 2 ^ w := by rw [Nat.pow_succ] at ha; omega
      have hb'' : b - 2 ^ w < 2 ^ w := by rw [Nat.pow_succ] at hb; omega
      have hm : ∀ n, 2 ^ w ≤ n → n - 2 ^ w < 2 ^ w →
          msbBits w n = msbBits w (n - 2 ^ w) := by
        intro n hn hsub
        rw [← msbBits_mod w n, Nat.mod_eq_sub_mod hn, Nat.mod_eq_of_lt hsub]
      rw [hm a (by omega) ha'', hm b (by omega) hb'', ih _ _ ha'' hb'']
      simp [Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (Nat.le_of_not_gt ha') ha,
        Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (Nat.le_of_not_gt hb') hb,
        compareOfLessAndEq, show a - 2 ^ w < b - 2 ^ w ↔ a < b by omega,
        show a - 2 ^ w = b - 2 ^ w ↔ a = b by omega]

private theorem compare_octetBits (a b : UInt8) :
    List.compareLex compare (octetBits a) (octetBits b) = compare a b := by
  change List.compareLex compare (msbBits 8 a.toNat) (msbBits 8 b.toNat) = compareOfLessAndEq a b
  rw [compare_msbBits _ _ _ a.toNat_lt_size b.toNat_lt_size]
  simp [compareOfLessAndEq, UInt8.lt_iff_toNat_lt, UInt8.toNat_inj]

private theorem compareLex_append {as bs cs ds : List Bool} (h : as.length = bs.length) :
    List.compareLex compare (as ++ cs) (bs ++ ds) =
      (List.compareLex compare as bs).then (List.compareLex compare cs ds) := by
  induction as generalizing bs with
  | nil => cases bs <;> simp_all [List.compareLex]
  | cons a as ih =>
    cases bs with
    | nil => simp at h
    | cons b bs =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp only [List.cons_append, List.compareLex_cons_cons, ih h]
      cases compare a b <;> rfl

private theorem compareLex_bits (xs ys : List UInt8) :
    List.compareLex compare (xs.flatMap octetBits) (ys.flatMap octetBits) =
      List.compareLex compare xs ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys <;> rfl
  | cons x xs ih =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      simp only [List.flatMap_cons, List.compareLex_cons_cons]
      rw [compareLex_append (as := octetBits x) (bs := octetBits y) rfl,
        compare_octetBits, ih]

theorem memcmp_bits (xs ys : List UInt8) (start otherStart count : Nat) :
    ListOps.memcmp (xs.flatMap octetBits) (8 * start) (ys.flatMap octetBits)
      (8 * otherStart) (8 * count) = ListOps.memcmp xs start ys otherStart count := by
  rw [ListOps.memcmp, slice_bits, slice_bits, compareLex_bits, ListOps.memcmp]

end Silmaril.Proofs.Prelude.Stream.Operations.Alignment
