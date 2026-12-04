module

public import Silmaril.Machine.Memory.Defs
public import Silmaril.Machine.Memory.Thms

public section

namespace Silmaril.Proofs.Machine.Memory

open Silmaril.Machine
open Silmaril.PossibleString

theorem determinize_apply_of_eq_singleton {p : Point UInt8} {address : Nat} {byte : UInt8}
    (h : p address = {byte}) : (Memory.determinize p).readByte? address = some byte := by
  classical
  have hex : ∃ b, p address = {b} := ⟨byte, h⟩
  have he : hex.choose = byte := Set.singleton_eq_singleton_iff.mp
    (hex.choose_spec.symm.trans h)
  change (Silmaril.PossibleString.Point.determinizeReader p address) = some byte
  simp only [Silmaril.PossibleString.Point.determinizeReader]
  simp [hex, he]

theorem determinize_apply_eq_some_iff {p : Point UInt8} {address : Nat} {byte : UInt8} :
    (Memory.determinize p).readByte? address = some byte ↔ p address = {byte} := by
  classical
  refine ⟨fun h => ?_, determinize_apply_of_eq_singleton⟩
  by_cases hex : ∃ b, p address = {b}
  · have hb := hex.choose_spec
    change Silmaril.PossibleString.Point.determinizeReader p address = some byte at h
    simp only [Silmaril.PossibleString.Point.determinizeReader] at h
    simp [hex] at h
    rw [h] at hb
    exact hb
  · change (if h : ∃ b, p address = {b} then some h.choose else none) = some byte at h
    simp [hex] at h

theorem determinize_apply_eq_none_iff {p : Point UInt8} {address : Nat} :
    (Memory.determinize p).readByte? address = none ↔ ¬ ∃ byte, p address = {byte} := by
  classical
  by_cases hex : ∃ b, p address = {b}
  · obtain ⟨b, hb⟩ := hex
    simp only [determinize_apply_of_eq_singleton hb, reduceCtorEq, false_iff, not_not]
    exact ⟨b, hb⟩
  · constructor
    · intro h
      change (if h : ∃ b, p address = {b} then some h.choose else none) = none at h
      simp [hex] at h
      exact hex
    · intro _
      change (if h : ∃ b, p address = {b} then some h.choose else none) = none
      simp [hex]

theorem determinize_apply_of_not_subsingleton {p : Point UInt8} {address : Nat}
    (h : ¬ (p address).Subsingleton) : (Memory.determinize p).readByte? address = none := by
  refine determinize_apply_eq_none_iff.mpr ?_
  rintro ⟨byte, hb⟩
  exact h (hb ▸ Set.subsingleton_singleton)

theorem determinize_apply_of_eq_empty {p : Point UInt8} {address : Nat}
    (h : p address = ∅) : (Memory.determinize p).readByte? address = none := by
  refine determinize_apply_eq_none_iff.mpr ?_
  rintro ⟨byte, hb⟩
  exact Set.singleton_ne_empty byte (hb ▸ h)

theorem determinize_point (m : Memory) : Memory.determinize m.point = m := by
  apply Memory.ext_agrees
  intro s v
  rw [Memory.coherent_iff, Memory.coherent_iff]
  have hp : (Memory.determinize m.point).point = m.point := by
    funext address
    cases h : m.readByte? address with
    | none =>
      rw [Memory.point_none _ _ (determinize_apply_of_eq_empty (Memory.point_none m address h)),
        Memory.point_none m address h]
    | some byte =>
      rw [Memory.point_some _ _ _ (determinize_apply_of_eq_singleton
        (Memory.point_some m address byte h)), Memory.point_some m address byte h]
  rw [hp]

theorem point_determinize_of_deterministic {p : Point UInt8} (hp : Deterministic p) :
    (Memory.determinize p).point = p := by
  funext address
  rcases (p address).eq_empty_or_nonempty with he | ⟨byte, hb⟩
  · rw [Memory.point_none _ _ (determinize_apply_of_eq_empty he), he]
  · have hs : p address = {byte} := (hp address).eq_singleton_of_mem hb
    rw [Memory.point_some _ _ _ (determinize_apply_of_eq_singleton hs), hs]

end Silmaril.Proofs.Machine.Memory
