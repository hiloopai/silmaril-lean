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

theorem overwrite_outside {α : Type u} (clearHoles : Bool) (m : PointMemory α)
    (destination : Nat) (source : PointMemory α) (length address : Nat)
    (h : address ∉ footprint destination length) :
    overwrite clearHoles m destination source length address = cell m address := by
  classical
  simp only [overwrite]
  split
  · rename_i hin
    exact False.elim (h hin)
  · rfl

theorem patch_preserves_nonfootprint {α : Type u} (m : PointMemory α) (destination : Nat)
    (source : PointMemory α) (length address : Nat) (h : address ∉ footprint destination length) :
    patch m destination source length address = cell m address := by
  exact overwrite_outside false m destination source length address h

theorem clearOverwrite_preserves_nonfootprint {α : Type u} (m : PointMemory α) (destination : Nat)
    (source : PointMemory α) (length address : Nat) (h : address ∉ footprint destination length) :
    clearOverwrite m destination source length address = cell m address := by
  exact overwrite_outside true m destination source length address h

theorem copy_mem {α : Type u} (m : PointMemory α) (source destination length offset : Nat)
    (h : offset < length) (hs : (cell m (source + offset)).Nonempty) :
    copy m source destination length (destination + offset) = cell m (source + offset) := by
  classical
  simp [copy, clearOverwrite, overwrite, slice, h, hs]

theorem copy_preserves_framed {α : Type u} (m : PointMemory α) (source destination length address : Nat)
    (h : address ∉ (footprint destination length ∪ readFootprint source length)) :
    copy m source destination length address = cell m address := by
  exact clearOverwrite_preserves_nonfootprint m destination (slice m source length) length address
    (fun ha => h (Set.mem_union_left _ ha))

example {α : Type} (m : PointMemory α) : (read m 4 3).length = 3 := by
  simp [read]

end Silmaril.Machine.PossibleMemory
