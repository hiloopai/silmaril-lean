module

public import Silmaril.Prelude.Stream.Operations.Packed.Defs
import Silmaril.Prelude.Stream.Operations.Thms
import Silmaril.Prelude.Bits.Thms
import Silmaril.Prelude.Bytes.Thms
import Init.Data.List.Nat.TakeDrop
import Init.Omega

public section

namespace Silmaril.Proofs.Prelude.Stream.Operations.Packed

open Silmaril.Streams

private theorem clipped_fits (length start count : Nat) :
    min start length + clippedCount length start count ≤ length := by
  unfold clippedCount
  omega

private theorem slice_clip {α : Type} (xs : List α) (start count : Nat) :
    ListOps.slice xs (min start xs.length) (clippedCount xs.length start count) =
      ListOps.slice xs start count := by
  by_cases h : start ≤ xs.length
  · rw [Nat.min_eq_left h]
    unfold ListOps.slice clippedCount
    by_cases hc : count ≤ xs.length - start
    · rw [Nat.min_eq_left hc]
    · have hl : (xs.drop start).length ≤ count := by simp; omega
      rw [Nat.min_eq_right (by omega), List.take_of_length_le hl,
        List.take_of_length_le (by simp)]
  · simp [ListOps.slice, Nat.min_eq_right (show xs.length ≤ start by omega),
      List.drop_eq_nil_of_le (show xs.length ≤ start by omega)]

private theorem split_counts (length : Nat) :
    clippedCount length 0 (splitLeftLength length) = splitLeftLength length ∧
      clippedCount length (splitLeftLength length) (length - splitLeftLength length) =
        length - splitLeftLength length := by
  simp [clippedCount, Nat.min_eq_left (splitLeftLength_le length)]

private theorem list_slice_split {α : Type} (xs : List α) :
    (ListOps.slice xs 0 (splitLeftLength xs.length),
      ListOps.slice xs (splitLeftLength xs.length) (xs.length - splitLeftLength xs.length)) =
    ListOps.split xs := by
  simp [ListOps.slice, ListOps.split, List.take_of_length_le]

namespace KBits

theorem toList_readClipped (xs : KBits) (start count : Nat) (h : xs.wf = true) :
    (xs.readClipped start count).toKBits.toList = ListOps.slice xs.toList start count := by
  rw [Silmaril.KBits.readClipped, Silmaril.KBits.toList_window_toKBits _ _ _ h (clipped_fits ..),
    ← Silmaril.KBits.length_toList xs h]
  exact slice_clip xs.toList start count

theorem valid_readClipped (xs : KBits) (start count : Nat) (h : xs.wf = true) :
    (xs.readClipped start count).valid = true :=
  Silmaril.KBits.window_valid _ _ _ h (clipped_fits ..)

theorem toList_sliceClipped (xs : KBits) (start count : Nat) (h : xs.wf = true) :
    (xs.sliceClipped start count).toList = ListOps.slice xs.toList start count := by
  rw [Silmaril.KBits.sliceClipped, Silmaril.KBits.toList_slice _ _ _ h (clipped_fits ..),
    ← Silmaril.KBits.length_toList xs h]
  exact slice_clip xs.toList start count

theorem wf_sliceClipped (xs : KBits) (start count : Nat) (h : xs.wf = true) :
    (xs.sliceClipped start count).wf = true :=
  Silmaril.KBits.wf_slice _ _ _ h (clipped_fits ..)

theorem split_lengths (xs : KBits) :
    xs.splitUnits.1.len = splitLeftLength xs.len ∧
    xs.splitUnits.2.len = xs.len - splitLeftLength xs.len := by
  simp only [Silmaril.KBits.splitUnits, Silmaril.KBits.sliceClipped, Silmaril.KBits.len_slice]
  exact split_counts xs.len

theorem toList_split (xs : KBits) (h : xs.wf = true) :
    (xs.splitUnits.1.toList, xs.splitUnits.2.toList) = ListOps.split xs.toList := by
  simp only [Silmaril.KBits.splitUnits, toList_sliceClipped _ _ _ h,
    ← Silmaril.KBits.length_toList xs h]
  exact list_slice_split xs.toList

end KBits

namespace KBytes

theorem toList_readClipped (xs : KBytes) (start count : Nat) (h : xs.wf = true) :
    (xs.readClipped start count).toList = ListOps.slice xs.toList start count := by
  change Silmaril.KBytes.unpack _ (xs.read _ _) = _
  rw [Silmaril.KBytes.unpack_read xs h (clipped_fits xs.len start count),
    ← Silmaril.KBytes.length_toList xs h]
  exact slice_clip xs.toList start count

theorem toList_sliceClipped (xs : KBytes) (start count : Nat) (h : xs.wf = true) :
    (xs.sliceClipped start count).toList = ListOps.slice xs.toList start count := by
  rw [Silmaril.KBytes.sliceClipped, Silmaril.KBytes.toList_slice _ _ _ h (clipped_fits ..),
    ← Silmaril.KBytes.length_toList xs h]
  exact slice_clip xs.toList start count

theorem wf_sliceClipped (xs : KBytes) (start count : Nat) (h : xs.wf = true) :
    (xs.sliceClipped start count).wf = true :=
  Silmaril.KBytes.wf_slice _ _ _ h (clipped_fits ..)

theorem split_lengths (xs : KBytes) :
    xs.splitUnits.1.len = splitLeftLength xs.len ∧
    xs.splitUnits.2.len = xs.len - splitLeftLength xs.len := by
  simp only [Silmaril.KBytes.splitUnits, Silmaril.KBytes.sliceClipped, Silmaril.KBytes.len_slice]
  exact split_counts xs.len

theorem toList_split (xs : KBytes) (h : xs.wf = true) :
    (xs.splitUnits.1.toList, xs.splitUnits.2.toList) = ListOps.split xs.toList := by
  simp only [Silmaril.KBytes.splitUnits, toList_sliceClipped _ _ _ h,
    ← Silmaril.KBytes.length_toList xs h]
  exact list_slice_split xs.toList

end KBytes

end Silmaril.Proofs.Prelude.Stream.Operations.Packed
