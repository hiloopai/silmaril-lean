module

public import Silmaril.Machine.PossibleMemory.Defs

@[expose] public section
namespace Silmaril.Machine.PossibleMemory

open Silmaril.PossibleString

theorem read_length {α : Type u} (m : PointMemory α) (address length : Nat) :
    (read m address length).length = length := by
  simp [read]

theorem read_mem {α : Type u} (m : PointMemory α) (address length offset : Nat)
    (h : offset < length) :
    (read m address length)[offset]'(by simp [read, h]) = cell m (address + offset) := by
  simp [read, List.getElem_map, List.getElem_range]

theorem read_mem_iff {α : Type u} (m : PointMemory α) (address length offset : Nat)
    (h : offset < length) (x : α) :
    x ∈ (read m address length)[offset]'(by simp [read, h]) ↔ x ∈ cell m (address + offset) := by
  rw [read_mem m address length offset h]

theorem read_result_mem {α : Type u} (m : PointMemory α) (address length offset : Nat)
    (h : offset < length) : cell m (address + offset) ⊆ readResult m address length := by
  intro x hx
  exact ⟨offset, h, hx⟩

theorem read_result_subset {α : Type u} (m : PointMemory α) (address length : Nat) :
    readResult m address length ⊆ {x | ∃ offset < length, x ∈ cell m (address + offset)} := by
  intro x hx
  exact hx

theorem slice_mem {α : Type u} (m : PointMemory α) (address length offset : Nat)
    (h : offset < length) : slice m address length offset = cell m (address + offset) := by
  simp [slice, h]

theorem slice_outside {α : Type u} (m : PointMemory α) (address length offset : Nat)
    (h : length ≤ offset) : slice m address length offset = ∅ := by
  simp [slice, h]

theorem slice_deterministic {α : Type u} {m : PointMemory α} (hm : Deterministic m)
    (address length : Nat) : Deterministic (slice m address length) := by
  intro offset
  by_cases h : offset < length
  · simpa [slice, cell, h] using hm (address + offset)
  · simp [slice, h]

theorem support_erase_subset {α : Type u} (m : PointMemory α) (region : Set Nat) :
    support (erase m region) ⊆ support m \ region := by
  intro address ha
  change (erase m region address).Nonempty at ha
  by_cases hr : address ∈ region
  · simp [erase, hr] at ha
  · refine ⟨?_, hr⟩
    change (cell m address).Nonempty
    simpa [erase, hr] using ha

theorem support_restriction_subset {α : Type u} (m : PointMemory α) (region : Set Nat) :
    support (restriction m region) ⊆ support m ∩ region := by
  intro address ha
  change (restriction m region address).Nonempty at ha
  by_cases hr : address ∈ region
  · refine ⟨?_, hr⟩
    change (cell m address).Nonempty
    simpa [restriction, hr] using ha
  · simp [restriction, hr] at ha

theorem support_patch_subset {α : Type u} (m source : PointMemory α)
    (destination length : Nat) :
    support (patch m destination source length) ⊆ support m ∪
      (support source).image (fun offset => destination + offset) := by
  classical
  intro address ha
  change (patch m destination source length address).Nonempty at ha
  by_cases hr : address ∈ rangeFootprint destination length
  · by_cases hs : (source (address - destination)).Nonempty
    · right
      refine ⟨address - destination, hs, ?_⟩
      simpa [Nat.add_comm] using Nat.sub_add_cancel (by exact hr.1)
    · left
      change (m address).Nonempty
      simpa [patch, overwrite, hr, hs, cell] using ha
  · exact Set.mem_union_left _ (by change (m address).Nonempty; simpa [patch, overwrite, hr, cell] using ha)

example : (support (fun i : Nat => if i = 2 then ({7} : Set Nat) else ∅)) ≠
    rangeFootprint 2 2 := by
  intro h
  have := Set.ext_iff.mp h 3
  simp [support, rangeFootprint] at this

theorem overwrite_outside {α : Type u} (clearHoles : Bool) (m : PointMemory α)
    (destination : Nat) (source : PointMemory α) (length address : Nat)
    (h : address ∉ rangeFootprint destination length) :
    overwrite clearHoles m destination source length address = cell m address := by
  classical
  simp only [overwrite]
  split
  · rename_i hin
    exact False.elim (h hin)
  · rfl

theorem patch_preserves_nonfootprint {α : Type u} (m : PointMemory α) (destination : Nat)
    (source : PointMemory α) (length address : Nat) (h : address ∉ rangeFootprint destination length) :
    patch m destination source length address = cell m address := by
  exact overwrite_outside false m destination source length address h

theorem clearOverwrite_preserves_nonfootprint {α : Type u} (m : PointMemory α) (destination : Nat)
    (source : PointMemory α) (length address : Nat) (h : address ∉ rangeFootprint destination length) :
    clearOverwrite m destination source length address = cell m address := by
  exact overwrite_outside true m destination source length address h

theorem copy_mem {α : Type u} (m : PointMemory α) (source destination length offset : Nat)
    (h : offset < length) (hs : (cell m (source + offset)).Nonempty) :
    copy m source destination length (destination + offset) = cell m (source + offset) := by
  classical
  have hr : destination + offset ∈ rangeFootprint destination length := by
    simp [rangeFootprint, h]
  simp [copy, clearOverwrite, overwrite, slice, h, hs, hr]

theorem copy_preserves_framed {α : Type u} (m : PointMemory α) (source destination length address : Nat)
    (h : address ∉ (rangeFootprint destination length ∪ readRange source length)) :
    copy m source destination length address = cell m address := by
  exact clearOverwrite_preserves_nonfootprint m destination (slice m source length) length address
    (fun ha => h (Set.mem_union_left _ ha))

example {α : Type} (m : PointMemory α) : (read m 4 3).length = 3 := by
  simp [read]

end Silmaril.Machine.PossibleMemory
