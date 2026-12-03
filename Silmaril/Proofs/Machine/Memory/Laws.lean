module

public import Silmaril.Machine.Memory.Defs

public section

namespace Silmaril.Proofs.Machine.Memory

open Silmaril.Machine
open Silmaril.PossibleString

theorem determinize_apply_of_eq_singleton {p : Point UInt8} {address : Nat} {byte : UInt8}
    (h : p address = {byte}) : Memory.determinize p address = some byte := by
  classical
  have hex : ∃ b, p address = {b} := ⟨byte, h⟩
  simp only [Memory.determinize, hex, ↓reduceDIte, Option.some.injEq]
  exact Set.singleton_eq_singleton_iff.mp (hex.choose_spec.symm.trans h)

theorem determinize_apply_eq_some_iff {p : Point UInt8} {address : Nat} {byte : UInt8} :
    Memory.determinize p address = some byte ↔ p address = {byte} := by
  classical
  refine ⟨fun h => ?_, determinize_apply_of_eq_singleton⟩
  by_cases hex : ∃ b, p address = {b}
  · have hb := hex.choose_spec
    simp only [Memory.determinize, hex, ↓reduceDIte, Option.some.injEq] at h
    rwa [h] at hb
  · simp [Memory.determinize, hex] at h

theorem determinize_apply_eq_none_iff {p : Point UInt8} {address : Nat} :
    Memory.determinize p address = none ↔ ¬ ∃ byte, p address = {byte} := by
  classical
  by_cases hex : ∃ b, p address = {b}
  · obtain ⟨b, hb⟩ := hex
    simp only [determinize_apply_of_eq_singleton hb, reduceCtorEq, false_iff, not_not]
    exact ⟨b, hb⟩
  · simp [Memory.determinize, hex]

theorem determinize_apply_of_not_subsingleton {p : Point UInt8} {address : Nat}
    (h : ¬ (p address).Subsingleton) : Memory.determinize p address = none := by
  refine determinize_apply_eq_none_iff.mpr ?_
  rintro ⟨byte, hb⟩
  exact h (hb ▸ Set.subsingleton_singleton)

theorem determinize_apply_of_eq_empty {p : Point UInt8} {address : Nat}
    (h : p address = ∅) : Memory.determinize p address = none := by
  refine determinize_apply_eq_none_iff.mpr ?_
  rintro ⟨byte, hb⟩
  exact Set.singleton_ne_empty byte (hb ▸ h)

theorem determinize_point (m : Memory) : Memory.determinize m.point = m := by
  funext address
  cases h : m address with
  | none => exact determinize_apply_of_eq_empty (Memory.point_none m address h)
  | some byte => exact determinize_apply_of_eq_singleton (Memory.point_some m address byte h)

theorem point_determinize_of_deterministic {p : Point UInt8} (hp : Deterministic p) :
    (Memory.determinize p).point = p := by
  funext address
  rcases (p address).eq_empty_or_nonempty with he | ⟨byte, hb⟩
  · rw [Memory.point_none _ _ (determinize_apply_of_eq_empty he), he]
  · have hs : p address = {byte} := (hp address).eq_singleton_of_mem hb
    rw [Memory.point_some _ _ _ (determinize_apply_of_eq_singleton hs), hs]

end Silmaril.Proofs.Machine.Memory
