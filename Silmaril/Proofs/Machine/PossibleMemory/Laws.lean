module

public import Silmaril.Machine.PossibleMemory.Defs

public section

namespace Silmaril.Proofs.Machine.PossibleMemory

open Silmaril.Machine
open Silmaril.Machine.PossibleMemory
open Silmaril.PossibleString

universe u

variable {α : Type u}

theorem read_getElem? (m : PointMemory α) {address length offset : Nat}
    (h : offset < length) : (read m address length)[offset]? = some (cell m (address + offset)) := by
  simp [PossibleMemory.read, h]

theorem readFillSet_length (zero : α) (m : PointMemory α) (address length : Nat) :
    (readFillSet zero m address length).length = length := by
  simp [readFillSet, PossibleMemory.read]

theorem readFill_length (zero : α) {m : PointMemory α} (hm : Deterministic m)
    (address length : Nat) : (readFill zero m hm address length).length = length := by
  simp [readFill, PossibleMemory.read]

theorem readFillSet_getElem?_of_nonempty (zero : α) (m : PointMemory α)
    {address length offset : Nat} (h : offset < length)
    (hs : (cell m (address + offset)).Nonempty) :
    (readFillSet zero m address length)[offset]? = some (cell m (address + offset)) := by
  classical
  simp only [readFillSet, List.getElem?_map, read_getElem? m h, Option.map_some, hs,
    ↓reduceIte]

theorem readFillSet_getElem?_of_eq_empty (zero : α) (m : PointMemory α)
    {address length offset : Nat} (h : offset < length)
    (he : cell m (address + offset) = ∅) :
    (readFillSet zero m address length)[offset]? = some {zero} := by
  classical
  simp only [readFillSet, List.getElem?_map, read_getElem? m h, Option.map_some, he,
    Set.not_nonempty_empty, ↓reduceIte]

theorem readFill_getElem?_of_mem (zero : α) {m : PointMemory α} (hm : Deterministic m)
    {address length offset : Nat} (h : offset < length) {value : α}
    (hv : value ∈ cell m (address + offset)) :
    (readFill zero m hm address length)[offset]? = some value := by
  classical
  have hs : cell m (address + offset) = {value} :=
    (hm (address + offset)).eq_singleton_of_mem hv
  have hex : ∃ v, cell m (address + offset) = {v} := ⟨value, hs⟩
  simp only [readFill, List.getElem?_map, read_getElem? m h, Option.map_some, hex, ↓reduceDIte,
    Option.some.injEq]
  exact Set.singleton_eq_singleton_iff.mp (hex.choose_spec.symm.trans hs)

theorem readFill_getElem?_of_eq_empty (zero : α) {m : PointMemory α} (hm : Deterministic m)
    {address length offset : Nat} (h : offset < length)
    (he : cell m (address + offset) = ∅) :
    (readFill zero m hm address length)[offset]? = some zero := by
  classical
  have hex : ¬ ∃ v, cell m (address + offset) = {v} := by
    rintro ⟨v, hv⟩
    exact Set.singleton_ne_empty v (hv ▸ he)
  simp only [readFill, List.getElem?_map, read_getElem? m h, Option.map_some, hex, ↓reduceDIte]

theorem readFillSet_eq_map_readFill (zero : α) {m : PointMemory α} (hm : Deterministic m)
    (address length : Nat) :
    readFillSet zero m address length =
      (readFill zero m hm address length).map (fun value => {value}) := by
  apply List.ext_getElem?
  intro offset
  by_cases h : offset < length
  · rw [List.getElem?_map]
    rcases (cell m (address + offset)).eq_empty_or_nonempty with he | ⟨v, hv⟩
    · rw [readFillSet_getElem?_of_eq_empty zero m h he,
        readFill_getElem?_of_eq_empty zero hm h he]
      rfl
    · have hs : cell m (address + offset) = {v} := (hm _).eq_singleton_of_mem hv
      rw [readFillSet_getElem?_of_nonempty zero m h ⟨v, hv⟩,
        readFill_getElem?_of_mem zero hm h hv, hs]
      rfl
  · rw [List.getElem?_eq_none (by rw [readFillSet_length]; omega), List.getElem?_map,
      List.getElem?_eq_none (by rw [readFill_length]; omega)]
    rfl

theorem readFill_point (zero : UInt8) (m : Memory) (address length : Nat) :
    readFill zero m.point m.deterministic_point address length =
      (List.range length).map (fun offset => (m (address + offset)).getD zero) := by
  apply List.ext_getElem?
  intro offset
  by_cases h : offset < length
  · rw [List.getElem?_map, List.getElem?_range h, Option.map_some]
    cases hm : m (address + offset) with
    | none =>
      exact readFill_getElem?_of_eq_empty zero _ h (Memory.point_none m _ hm)
    | some byte =>
      exact readFill_getElem?_of_mem zero _ h (Memory.point_of_some m _ byte hm)
  · rw [List.getElem?_eq_none (by rw [readFill_length]; omega), List.getElem?_map,
      List.getElem?_eq_none (by simp; omega)]
    rfl

end Silmaril.Proofs.Machine.PossibleMemory
