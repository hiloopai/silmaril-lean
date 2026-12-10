module

public import Silmaril.Numeric.Superaccumulator.Buffered.Defs
import Silmaril.Proofs.Numeric.Superaccumulator.Buffered.Batch

/-! # Isolating one finite bin in the sparse tree traversal -/

public section

namespace Silmaril.Proofs.Numeric.Superaccumulator.Buffered

open Silmaril.Numeric.Superaccumulator.Buffered

private theorem distinct (m : Bins) : m.toList.Nodup := by
  apply m.distinct_keys_toList.imp
  rintro x y h rfl
  simp at h

private theorem isolate (m : Bins) (i : ℕ) (b : Batch) (h : m[i]? = some b) :
    m.toList.Perm ((i, b) :: (m.erase i).toList) := by
  apply (List.perm_ext_iff_of_nodup (distinct m) (by simp [distinct])).mpr
  rintro ⟨j, v⟩
  by_cases e : i = j
  · subst j; simp [h, eq_comm]
  · simp [Std.ExtTreeMap.getElem?_erase, e, Ne.symm e]

private theorem pending_list (m : Bins) :
    pending m = (m.toList.map (fun p => p.2.grid p.1)).sum := by
  rw [pending, Std.ExtTreeMap.foldl_eq_foldl_toList, List.sum_eq_foldl, List.foldl_map]

theorem pending_split (m : Bins) (i : ℕ) :
    pending m = (m[i]?.getD {}).grid i + pending (m.erase i) := by
  cases h : m[i]? with
  | none =>
    have e : m.erase i = m := by
      apply Std.ExtTreeMap.ext_getElem?
      intro j
      by_cases hj : i = j
      · subst j; simp [h]
      · simp [Std.ExtTreeMap.getElem?_erase, hj]
    simp only [Option.getD_none, grid_empty, zero_add, e]
  | some b =>
    rw [pending_list, pending_list]
    exact ((isolate m i b h).map (fun p => p.2.grid p.1)).sum_eq.trans (List.sum_cons ..)

theorem pending_insert (m : Bins) (i : ℕ) (b : Batch) :
    pending (m.insert i b) = b.grid i + pending (m.erase i) := by
  have e : (m.insert i b).erase i = m.erase i := by
    apply Std.ExtTreeMap.ext_getElem?
    intro j
    by_cases h : i = j <;>
      simp [Std.ExtTreeMap.getElem?_erase, Std.ExtTreeMap.getElem?_insert, h]
  rw [pending_split (m.insert i b) i, e]
  simp

theorem size_le {a : Acc} (h : a.Valid) : a.bins.size ≤ 4094 := by
  have keys (i : ℕ) (hi : i ∈ a.bins.keys) : i < 4096 ∧ exponent i ≠ 2047 := by
    rw [Std.ExtTreeMap.mem_keys, Std.ExtTreeMap.mem_iff_isSome_getElem?,
      Option.isSome_iff_exists] at hi
    obtain ⟨b, hb⟩ := hi
    exact ⟨(h i b hb).1, (h i b hb).2.1⟩
  have hd : (2047 :: 4095 :: a.bins.keys).Nodup := by
    have h₁ : 2047 ∉ a.bins.keys := fun hi => (keys _ hi).2 rfl
    have h₂ : 4095 ∉ a.bins.keys := fun hi => (keys _ hi).2 rfl
    simp [h₁, h₂, a.bins.nodup_keys]
  have hs : (2047 :: 4095 :: a.bins.keys) ⊆ List.range 4096 := by
    intro i hi
    simp only [List.mem_cons] at hi
    rw [List.mem_range]
    rcases hi with rfl | rfl | hi
    · decide
    · decide
    · exact (keys i hi).1
  have := hd.length_le_of_subset hs
  simp at this
  omega

end Silmaril.Proofs.Numeric.Superaccumulator.Buffered
