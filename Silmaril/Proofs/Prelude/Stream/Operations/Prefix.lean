module

public import Silmaril.Prelude.Stream.Operations.Defs
import Init.Data.List.Nat.TakeDrop
import Init.Omega

public section

namespace Silmaril.Proofs.Prelude.Stream.Operations

open Silmaril.Streams

universe u

variable {α : Type u}

theorem splitLeftLength_le (n : Nat) : splitLeftLength n ≤ n := by
  unfold splitLeftLength
  split
  · exact Nat.le_of_lt (BinTree.leftLeaves_lt ‹1 < n›)
  · exact Nat.le_refl n

theorem splitLeftLength_pow (exponent : Nat) :
    splitLeftLength (2 ^ (exponent + 1)) = 2 ^ exponent := by
  have hpos := Nat.two_pow_pos exponent
  have hpow : 2 ^ (exponent + 1) = 2 ^ exponent * 2 := Nat.pow_succ ..
  have hmany : 1 < 2 ^ (exponent + 1) := by omega
  have hnz : 2 ^ (exponent + 1) - 1 ≠ 0 := by omega
  have hlog : (2 ^ (exponent + 1) - 1).log2 = exponent :=
    (Nat.log2_eq_iff hnz).2 ⟨by omega, by omega⟩
  simp [splitLeftLength, hmany, BinTree.leftLeaves, hlog]

theorem list_split_lengths (xs : List α) :
    (ListOps.split xs).1.length = splitLeftLength xs.length ∧
    (ListOps.split xs).2.length = xs.length - splitLeftLength xs.length := by
  simp [ListOps.split, Nat.min_eq_left (splitLeftLength_le xs.length)]

namespace Indexed

open Streams.Indexed (getElem?_toList length_toList)

theorem toList_ofList [Inhabited α] (xs : List α) : (Indexed.ofList xs).toList = xs := by
  apply List.ext_getElem?
  intro i
  rw [getElem?_toList]
  by_cases h : i < xs.length
  · simp [Streams.Indexed.get?, Streams.Indexed.ofList, h]
  · simp [Streams.Indexed.get?, Streams.Indexed.ofList, h]

theorem toList_cat (xs ys : Indexed α) : (xs.cat ys).toList = xs.toList ++ ys.toList := by
  apply List.ext_getElem?
  intro i
  simp only [getElem?_toList, List.getElem?_append, length_toList, Streams.Indexed.get?,
    Streams.Indexed.cat]
  by_cases h : i < xs.length
  · simp [h, show i < xs.length + ys.length by omega]
  · simp [h, show i < xs.length + ys.length ↔ i - xs.length < ys.length by omega]

theorem toList_take (xs : Indexed α) (count : Nat) :
    (xs.take count).toList = xs.toList.take count := by
  apply List.ext_getElem?
  intro i
  simp only [List.getElem?_take, getElem?_toList, Streams.Indexed.get?, Streams.Indexed.take]
  by_cases h : i < count <;> simp [h, Nat.lt_min]

theorem toList_drop (xs : Indexed α) (count : Nat) :
    (xs.drop count).toList = xs.toList.drop count := by
  apply List.ext_getElem?
  intro i
  simp only [List.getElem?_drop, getElem?_toList, Streams.Indexed.get?, Streams.Indexed.drop]
  simp only [show i < xs.length - count ↔ count + i < xs.length by omega]

theorem toList_slice (xs : Indexed α) (start count : Nat) :
    (xs.slice start count).toList = ListOps.slice xs.toList start count := by
  rw [Streams.Indexed.slice, toList_take, toList_drop, ListOps.slice]

theorem toList_overwrite (dst repl : Indexed α) (start : Nat) :
    (dst.overwrite start repl).toList =
      dst.toList.take start ++ repl.toList.take (clippedCount dst.length start repl.length) ++
        dst.toList.drop (start + clippedCount dst.length start repl.length) := by
  apply List.ext_getElem?
  intro i
  simp only [getElem?_toList, List.getElem?_append, List.getElem?_take, List.getElem?_drop,
    List.length_append, List.length_take, length_toList, Streams.Indexed.get?,
    Streams.Indexed.overwrite, clippedCount]
  simp only [Nat.min_eq_left (Nat.min_le_left repl.length (dst.length - start))]
  by_cases hd : i < dst.length
  · by_cases hs : i < start
    · have hprefix : i < min start dst.length := by omega
      have hspan : i < min start dst.length + min repl.length (dst.length - start) := by omega
      simp only [ite_eq_left hd, ite_eq_left hs, ite_eq_left hprefix, ite_eq_left hspan,
        ite_eq_right (show ¬(start ≤ i ∧ i - start < repl.length) by omega)]
    · have hstart : start ≤ dst.length := by omega
      have hsi : start ≤ i := by omega
      rw [Nat.min_eq_left hstart]
      by_cases hr : i - start < repl.length
      · have hw : i - start < min repl.length (dst.length - start) := by omega
        have hspan : i < start + min repl.length (dst.length - start) := by omega
        simp only [ite_eq_left hd, ite_eq_left (And.intro hsi hr), ite_eq_left hspan, ite_eq_right hs, ite_eq_left hw, ite_eq_left hr]
      · have hspan : ¬i < start + min repl.length (dst.length - start) := by omega
        have hi : start + min repl.length (dst.length - start) +
            (i - (start + min repl.length (dst.length - start))) = i := by omega
        simp only [ite_eq_left hd, ite_eq_right (show ¬(start ≤ i ∧ i - start < repl.length) by simp [hr]),
          ite_eq_right hspan, hi]
  · have hspan : ¬i < min start dst.length + min repl.length (dst.length - start) := by omega
    have hright : ¬(start + min repl.length (dst.length - start) +
        (i - (min start dst.length + min repl.length (dst.length - start))) < dst.length) :=
      by omega
    simp only [ite_eq_right hd, ite_eq_right hspan, ite_eq_right hright]

theorem toList_memcpy (dst src : Indexed α) (dstStart srcStart count : Nat) :
    (dst.memcpy dstStart src srcStart count).toList =
      ListOps.memcpy dst.toList dstStart src.toList srcStart count := by
  rw [Streams.Indexed.memcpy, toList_overwrite, toList_slice]
  simp only [ListOps.memcpy, ListOps.slice, length_toList, List.take_take]
  have h : (src.slice srcStart count).length = clippedCount src.length srcStart count := rfl
  rw [h]
  have hn : clippedCount dst.length dstStart (clippedCount src.length srcStart count) ≤ count :=
    Nat.le_trans (Nat.min_le_left ..) (Nat.min_le_left ..)
  rw [Nat.min_eq_left hn]
  rfl

theorem toList_memset (dst : Indexed α) (start count : Nat) (value : α) :
    (dst.memset start count value).toList = ListOps.memset dst.toList start count value := by
  rw [Streams.Indexed.memset, toList_overwrite]
  have hrepl : (⟨count, fun _ => value⟩ : Indexed α).toList = List.replicate count value := by
    apply List.ext_getElem?
    intro i
    simp [getElem?_toList, Streams.Indexed.get?, List.getElem?_replicate]
  have hn : clippedCount dst.length start count ≤ count := Nat.min_le_left ..
  simp [ListOps.memset, hrepl, length_toList, Nat.min_eq_left hn]

theorem toList_memchr [BEq α] (xs : Indexed α) (start count : Nat) (value : α) :
    xs.memchr start count value = ListOps.memchr xs.toList start count value := by
  rw [Streams.Indexed.memchr, toList_slice, ListOps.memchr]

theorem toList_memcmp [Ord α] (xs ys : Indexed α) (start otherStart count : Nat) :
    xs.memcmp start ys otherStart count = ListOps.memcmp xs.toList start ys.toList otherStart count := by
  rw [Streams.Indexed.memcmp, toList_slice, toList_slice, ListOps.memcmp]

theorem toList_split (xs : Indexed α) :
    (xs.split.1.toList, xs.split.2.toList) = ListOps.split xs.toList := by
  simp [Streams.Indexed.split, ListOps.split, length_toList, toList_take, toList_drop]

theorem split_lengths (xs : Indexed α) :
    xs.split.1.length = splitLeftLength xs.length ∧
    xs.split.2.length = xs.length - splitLeftLength xs.length := by
  exact ⟨Nat.min_eq_left (splitLeftLength_le xs.length), rfl⟩

theorem split_reconstruct (xs : Indexed α) :
    (xs.split.1.cat xs.split.2).toList = xs.toList := by
  rw [toList_cat]
  simp [Streams.Indexed.split, toList_take, toList_drop]

end Indexed

namespace Observed

open Streams.Observed (ofIndexed ofList toList toIndexed)

theorem toList_ofList [Inhabited α] (xs : List α) : (ofList xs).toList = xs :=
  Indexed.toList_ofList xs

theorem toList_injective {xs ys : Observed α} (h : xs.toList = ys.toList) : xs = ys := by
  induction xs using Quotient.inductionOn with
  | _ x =>
    induction ys using Quotient.inductionOn with
    | _ y => exact Quotient.sound (show x.toList = y.toList from h)

theorem ofList_toList [Inhabited α] (xs : Observed α) : ofList xs.toList = xs :=
  toList_injective (toList_ofList xs.toList)

theorem toList_toIndexed [Inhabited α] (xs : Observed α) :
    xs.toIndexed.toList = xs.toList := by
  induction xs using Quotient.inductionOn with
  | _ x =>
    apply List.ext_getElem?
    intro i
    rw [Streams.Indexed.getElem?_toList]
    change (if i < x.length then some ((x.get? i).getD default) else none) = x.toList[i]?
    rw [Streams.Indexed.getElem?_toList]
    by_cases hi : i < x.length <;> simp [Streams.Indexed.get?, hi]

theorem length_eq (xs : Observed α) : xs.length = xs.toList.length := by
  induction xs using Quotient.inductionOn with
  | _ x => exact (Streams.Indexed.length_toList x).symm

theorem split_lengths [Inhabited α] (xs : Observed α) :
    xs.split.1.length = splitLeftLength xs.length ∧
    xs.split.2.length = xs.length - splitLeftLength xs.length :=
  Indexed.split_lengths xs.toIndexed

theorem split_reconstruct [Inhabited α] (xs : Observed α) :
    xs.split.1.cat xs.split.2 = xs := by
  apply toList_injective
  change ((xs.split.1.toIndexed).cat (xs.split.2.toIndexed)).toList = xs.toList
  rw [Indexed.toList_cat, toList_toIndexed, toList_toIndexed]
  change xs.toIndexed.split.1.toList ++ xs.toIndexed.split.2.toList = xs.toList
  rw [← Indexed.toList_cat, Indexed.split_reconstruct, toList_toIndexed]

end Observed

end Silmaril.Proofs.Prelude.Stream.Operations
