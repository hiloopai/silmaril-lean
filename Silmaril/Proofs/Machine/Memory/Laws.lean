module

public import Silmaril.Machine.Memory.Defs
import Silmaril.Prelude.CellMap.Thms

public section

namespace Silmaril.Proofs.Machine.Memory

open Silmaril.Machine
open Silmaril.PossibleString

theorem determinize_apply (p : Point UInt8) (address : Nat) :
    Memory.determinize p address = Silmaril.CellMap.singletonValue? (p address) := rfl

theorem determinize_apply_eq_some_iff {p : Point UInt8} {address : Nat} {byte : UInt8} :
    Memory.determinize p address = some byte ↔ p address = {byte} := by
  rw [determinize_apply, Silmaril.CellMap.singletonValue?_eq_some_iff]

theorem determinize_apply_of_eq_singleton {p : Point UInt8} {address : Nat} {byte : UInt8}
    (h : p address = {byte}) : Memory.determinize p address = some byte :=
  determinize_apply_eq_some_iff.mpr h

theorem determinize_apply_eq_none_iff {p : Point UInt8} {address : Nat} :
    Memory.determinize p address = none ↔ ¬ ∃ byte, p address = {byte} := by
  rw [determinize_apply, Silmaril.CellMap.singletonValue?_eq_none_iff]

theorem determinize_apply_of_not_subsingleton {p : Point UInt8} {address : Nat}
    (h : ¬ (p address).Subsingleton) : Memory.determinize p address = none := by
  rw [determinize_apply, Silmaril.CellMap.singletonValue?_of_not_subsingleton h]

theorem determinize_apply_of_eq_empty {p : Point UInt8} {address : Nat}
    (h : p address = ∅) : Memory.determinize p address = none := by
  rw [determinize_apply, h, Silmaril.CellMap.singletonValue?_empty]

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
