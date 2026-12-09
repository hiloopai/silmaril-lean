module

public import Silmaril.Prelude.Stream.Operations.Defs
import Silmaril.Proofs.Prelude.Stream.Operations.Prefix
import Init.Data.List.TakeDrop

public section

namespace Silmaril.Streams

universe u

variable {α : Type u}

theorem splitLeftLength_le (n : Nat) : splitLeftLength n ≤ n :=
  Proofs.Prelude.Stream.Operations.splitLeftLength_le n

theorem splitLeftLength_of_large {n : Nat} (h : 1 < n) :
    splitLeftLength n = BinTree.leftLeaves n := by simp [splitLeftLength, h]

/-- A power of two splits into equal halves, including the two-unit case. -/
theorem splitLeftLength_pow (exponent : Nat) :
    splitLeftLength (2 ^ (exponent + 1)) = 2 ^ exponent :=
  Proofs.Prelude.Stream.Operations.splitLeftLength_pow exponent

namespace ListOps

theorem split_lengths (xs : List α) :
    (split xs).1.length = splitLeftLength xs.length ∧
    (split xs).2.length = xs.length - splitLeftLength xs.length :=
  Proofs.Prelude.Stream.Operations.list_split_lengths xs

theorem split_reconstruct (xs : List α) : (split xs).1 ++ (split xs).2 = xs :=
  List.take_append_drop _ _

end ListOps

namespace Indexed

@[simp] theorem toList_ofList [Inhabited α] (xs : List α) : (ofList xs).toList = xs :=
  Proofs.Prelude.Stream.Operations.Indexed.toList_ofList xs

theorem getD_of_length_le [Inhabited α] (xs : Indexed α) {i : Nat} (h : xs.length ≤ i) :
    xs.getD i = default := by simp [getD, get?, Nat.not_lt_of_ge h]

theorem getD_of_lt_length [Inhabited α] (xs : Indexed α) {i : Nat} (h : i < xs.length) :
    xs.getD i = xs.get i := by simp [getD, get?, h]

theorem toList_cat (xs ys : Indexed α) : (xs.cat ys).toList = xs.toList ++ ys.toList :=
  Proofs.Prelude.Stream.Operations.Indexed.toList_cat xs ys

theorem toList_take (xs : Indexed α) (count : Nat) :
    (xs.take count).toList = xs.toList.take count :=
  Proofs.Prelude.Stream.Operations.Indexed.toList_take xs count

theorem toList_drop (xs : Indexed α) (count : Nat) :
    (xs.drop count).toList = xs.toList.drop count :=
  Proofs.Prelude.Stream.Operations.Indexed.toList_drop xs count

theorem toList_slice (xs : Indexed α) (start count : Nat) :
    (xs.slice start count).toList = ListOps.slice xs.toList start count :=
  Proofs.Prelude.Stream.Operations.Indexed.toList_slice xs start count

theorem toList_memcpy (dst src : Indexed α) (dstStart srcStart count : Nat) :
    (dst.memcpy dstStart src srcStart count).toList =
      ListOps.memcpy dst.toList dstStart src.toList srcStart count :=
  Proofs.Prelude.Stream.Operations.Indexed.toList_memcpy dst src dstStart srcStart count

theorem toList_memset (dst : Indexed α) (start count : Nat) (value : α) :
    (dst.memset start count value).toList = ListOps.memset dst.toList start count value :=
  Proofs.Prelude.Stream.Operations.Indexed.toList_memset dst start count value

theorem toList_memchr [BEq α] (xs : Indexed α) (start count : Nat) (value : α) :
    xs.memchr start count value = ListOps.memchr xs.toList start count value :=
  Proofs.Prelude.Stream.Operations.Indexed.toList_memchr xs start count value

theorem toList_memcmp [Ord α] (xs ys : Indexed α) (start otherStart count : Nat) :
    xs.memcmp start ys otherStart count = ListOps.memcmp xs.toList start ys.toList otherStart count :=
  Proofs.Prelude.Stream.Operations.Indexed.toList_memcmp xs ys start otherStart count

theorem toList_split (xs : Indexed α) :
    (xs.split.1.toList, xs.split.2.toList) = ListOps.split xs.toList :=
  Proofs.Prelude.Stream.Operations.Indexed.toList_split xs

theorem split_lengths (xs : Indexed α) :
    xs.split.1.length = splitLeftLength xs.length ∧
    xs.split.2.length = xs.length - splitLeftLength xs.length :=
  Proofs.Prelude.Stream.Operations.Indexed.split_lengths xs

/-- Reconstruction is equality of observed prefixes. -/
theorem split_reconstruct (xs : Indexed α) :
    (xs.split.1.cat xs.split.2).toList = xs.toList :=
  Proofs.Prelude.Stream.Operations.Indexed.split_reconstruct xs

end Indexed

namespace Observed

@[simp] theorem toList_ofIndexed (xs : Indexed α) : (ofIndexed xs).toList = xs.toList := rfl

@[simp] theorem toList_ofList [Inhabited α] (xs : List α) : (ofList xs).toList = xs :=
  Proofs.Prelude.Stream.Operations.Observed.toList_ofList xs

theorem eq_of_toList_eq {xs ys : Observed α} (h : xs.toList = ys.toList) : xs = ys :=
  Proofs.Prelude.Stream.Operations.Observed.toList_injective h

@[simp] theorem ofList_toList [Inhabited α] (xs : Observed α) : ofList xs.toList = xs :=
  Proofs.Prelude.Stream.Operations.Observed.ofList_toList xs

@[simp] theorem toList_toIndexed [Inhabited α] (xs : Observed α) :
    xs.toIndexed.toList = xs.toList :=
  Proofs.Prelude.Stream.Operations.Observed.toList_toIndexed xs

theorem length_eq (xs : Observed α) : xs.length = xs.toList.length :=
  Proofs.Prelude.Stream.Operations.Observed.length_eq xs

theorem toList_cat [Inhabited α] (xs ys : Observed α) :
    (xs.cat ys).toList = xs.toList ++ ys.toList := by
  simp [cat, Indexed.toList_cat]

theorem toList_take [Inhabited α] (xs : Observed α) (count : Nat) :
    (xs.take count).toList = xs.toList.take count := by
  simp [take, Indexed.toList_take]

theorem toList_drop [Inhabited α] (xs : Observed α) (count : Nat) :
    (xs.drop count).toList = xs.toList.drop count := by
  simp [drop, Indexed.toList_drop]

theorem toList_slice [Inhabited α] (xs : Observed α) (start count : Nat) :
    (xs.slice start count).toList = ListOps.slice xs.toList start count := by
  simp [slice, Indexed.toList_slice]

theorem toList_memcpy [Inhabited α] (dst src : Observed α) (dstStart srcStart count : Nat) :
    (dst.memcpy dstStart src srcStart count).toList =
      ListOps.memcpy dst.toList dstStart src.toList srcStart count := by
  simp [memcpy, Indexed.toList_memcpy]

theorem toList_memset [Inhabited α] (dst : Observed α) (start count : Nat) (value : α) :
    (dst.memset start count value).toList = ListOps.memset dst.toList start count value := by
  simp [memset, Indexed.toList_memset]

theorem ofIndexed_cat [Inhabited α] (xs ys : Indexed α) :
    ofIndexed (xs.cat ys) = (ofIndexed xs).cat (ofIndexed ys) :=
  eq_of_toList_eq (by simp [Indexed.toList_cat, toList_cat])

theorem ofIndexed_take [Inhabited α] (xs : Indexed α) (count : Nat) :
    ofIndexed (xs.take count) = (ofIndexed xs).take count :=
  eq_of_toList_eq (by simp [Indexed.toList_take, toList_take])

theorem ofIndexed_drop [Inhabited α] (xs : Indexed α) (count : Nat) :
    ofIndexed (xs.drop count) = (ofIndexed xs).drop count :=
  eq_of_toList_eq (by simp [Indexed.toList_drop, toList_drop])

theorem ofIndexed_slice [Inhabited α] (xs : Indexed α) (start count : Nat) :
    ofIndexed (xs.slice start count) = (ofIndexed xs).slice start count :=
  eq_of_toList_eq (by simp [Indexed.toList_slice, toList_slice])

theorem ofIndexed_memcpy [Inhabited α] (dst src : Indexed α) (dstStart srcStart count : Nat) :
    ofIndexed (dst.memcpy dstStart src srcStart count) =
      (ofIndexed dst).memcpy dstStart (ofIndexed src) srcStart count :=
  eq_of_toList_eq (by simp [Indexed.toList_memcpy, toList_memcpy])

theorem ofIndexed_memset [Inhabited α] (dst : Indexed α) (start count : Nat) (value : α) :
    ofIndexed (dst.memset start count value) = (ofIndexed dst).memset start count value :=
  eq_of_toList_eq (by simp [Indexed.toList_memset, toList_memset])

theorem toList_memchr [Inhabited α] [BEq α] (xs : Observed α) (start count : Nat) (value : α) :
    xs.memchr start count value = ListOps.memchr xs.toList start count value := by
  simp [memchr, Indexed.toList_memchr]

theorem toList_memcmp [Inhabited α] [Ord α] (xs ys : Observed α) (start otherStart count : Nat) :
    xs.memcmp start ys otherStart count = ListOps.memcmp xs.toList start ys.toList otherStart count :=
  by simp [memcmp, Indexed.toList_memcmp]

theorem ofIndexed_memchr [Inhabited α] [BEq α] (xs : Indexed α) (start count : Nat) (value : α) :
    (ofIndexed xs).memchr start count value = xs.memchr start count value := by
  simp only [toList_memchr, Indexed.toList_memchr, toList_ofIndexed]

theorem ofIndexed_memcmp [Inhabited α] [Ord α] (xs ys : Indexed α) (start otherStart count : Nat) :
    (ofIndexed xs).memcmp start (ofIndexed ys) otherStart count =
      xs.memcmp start ys otherStart count := by
  simp only [toList_memcmp, Indexed.toList_memcmp, toList_ofIndexed]

theorem toList_split [Inhabited α] (xs : Observed α) :
    (xs.split.1.toList, xs.split.2.toList) = ListOps.split xs.toList := by
  simpa only [split, toList_ofIndexed, toList_toIndexed] using Indexed.toList_split xs.toIndexed

theorem split_lengths [Inhabited α] (xs : Observed α) :
    xs.split.1.length = splitLeftLength xs.length ∧
    xs.split.2.length = xs.length - splitLeftLength xs.length :=
  Proofs.Prelude.Stream.Operations.Observed.split_lengths xs

theorem split_reconstruct [Inhabited α] (xs : Observed α) :
    xs.split.1.cat xs.split.2 = xs :=
  Proofs.Prelude.Stream.Operations.Observed.split_reconstruct xs

end Observed

end Silmaril.Streams
