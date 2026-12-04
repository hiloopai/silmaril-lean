module

public import Silmaril.Prelude.CellMap.Defs
public import Mathlib.Data.Set.Subsingleton

public section

namespace Silmaril.Proofs.Prelude.CellMap

open Silmaril Silmaril.CellMap

universe u

variable {α : Type u}

theorem singletonValue?_of_eq_singleton {x : Set α} {value : α} (h : x = {value}) :
    singletonValue? x = some value := by
  classical
  have hex : ∃ v, x = {v} := ⟨value, h⟩
  simp only [singletonValue?, hex, ↓reduceDIte, Option.some.injEq]
  exact Set.singleton_eq_singleton_iff.mp (hex.choose_spec.symm.trans h)

theorem singletonValue?_eq_some_iff {x : Set α} {value : α} :
    singletonValue? x = some value ↔ x = {value} := by
  classical
  refine ⟨fun h => ?_, singletonValue?_of_eq_singleton⟩
  by_cases hex : ∃ v, x = {v}
  · have hv := hex.choose_spec
    simp only [singletonValue?, hex, ↓reduceDIte, Option.some.injEq] at h
    rwa [h] at hv
  · simp [singletonValue?, hex] at h

theorem singletonValue?_eq_none_iff {x : Set α} :
    singletonValue? x = none ↔ ¬ ∃ value, x = {value} := by
  classical
  by_cases hex : ∃ v, x = {v}
  · obtain ⟨v, hv⟩ := hex
    simp only [singletonValue?_of_eq_singleton hv, reduceCtorEq, false_iff, not_not]
    exact ⟨v, hv⟩
  · simp [singletonValue?, hex]

theorem singletonValue?_of_not_subsingleton {x : Set α} (h : ¬ x.Subsingleton) :
    singletonValue? x = none := by
  refine singletonValue?_eq_none_iff.mpr ?_
  rintro ⟨value, hv⟩
  exact h (hv ▸ Set.subsingleton_singleton)

theorem singletonValue?_empty : singletonValue? (∅ : Set α) = none := by
  refine singletonValue?_eq_none_iff.mpr ?_
  rintro ⟨value, hv⟩
  exact Set.singleton_ne_empty value hv.symm

theorem mem_iff_singletonValue?_eq_some {x : Set α} (hx : x.Subsingleton) {value : α} :
    value ∈ x ↔ singletonValue? x = some value := by
  rw [singletonValue?_eq_some_iff]
  exact ⟨hx.eq_singleton_of_mem, fun h => h ▸ rfl⟩

end Silmaril.Proofs.Prelude.CellMap
