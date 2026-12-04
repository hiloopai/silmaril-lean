module

public import Silmaril.Machine.Memory.Footprint.Defs
import Silmaril.Prelude.PossibleString.Footprint.Point.Thms

public section
namespace Silmaril.Proofs.Machine.Memory.Footprint

open Silmaril.Machine Silmaril.PossibleString Silmaril.PossibleString.Footprint Silmaril.Footprint

variable {s : Footprint} {m : Memory} {i : Nat}

private theorem mem_point (m : Memory) (i : Nat) (x : UInt8) :
    x ∈ m.point i ↔ m.readByte? i = some x := (m.readByte?_iff i x).symm

theorem point_restrictScope' [DecidablePred (· ∈ s)] (m : Memory) :
    (Memory.restrictScope s m).point = restrict s.cells m.point := by
  funext i
  apply Set.ext
  intro x
  rw [mem_point (Memory.restrictScope s m) i x]
  rw [Memory.restrictScope_readByte?]
  by_cases h : i ∈ s
  · simp only [h]
    rw [restrict_apply_of_mem h]
    exact (mem_point m i x).symm
  · simp only [h]
    rw [restrict_apply_of_not_mem h]
    simp

theorem point_eraseScope' [DecidablePred (· ∈ s)] (m : Memory) :
    (Memory.eraseScope s m).point = Silmaril.PossibleString.Footprint.erase s m.point := by
  funext i
  apply Set.ext
  intro x
  rw [mem_point (Memory.eraseScope s m) i x]
  rw [Memory.eraseScope_readByte?]
  by_cases h : i ∈ s
  · simp only [h]
    rw [erase_apply_of_mem h]
    simp
  · simp only [h]
    rw [erase_apply_of_not_mem h]
    exact (mem_point m i x).symm

theorem point_overwriteScope' [DecidablePred (· ∈ s)] (q p : Memory) :
    (Memory.overwriteScope s q p).point = Silmaril.PossibleString.Footprint.overwrite s q.point p.point := by
  funext i
  apply Set.ext
  intro x
  rw [mem_point (Memory.overwriteScope s q p) i x]
  rw [Memory.overwriteScope_readByte?]
  by_cases h : i ∈ s
  · simp only [h]
    rw [overwrite_apply_of_mem h]
    exact (mem_point q i x).symm
  · simp only [h]
    rw [overwrite_apply_of_not_mem h]
    exact (mem_point p i x).symm

theorem point_patchDefined' (q p : Memory) :
    (Memory.patchDefined q p).point = Silmaril.PossibleString.Footprint.patch q.point p.point := by
  funext i
  apply Set.ext
  intro x
  rw [mem_point (Memory.patchDefined q p) i x]
  rw [Memory.patchDefined_readByte?]
  cases hq : q.readByte? i with
  | none =>
    cases hp : p.readByte? i with
    | none =>
      rw [patch_apply_hole (Memory.point_none q i hq)]
      simp [hp]
    | some b =>
      rw [patch_apply_hole (Memory.point_none q i hq)]
      simp [hp, eq_comm]
  | some b =>
    cases hp : p.readByte? i with
    | none =>
      rw [patch_apply_of_nonempty (by
        rw [Memory.point_some q i b hq]
        exact Set.singleton_nonempty _)]
      simp [hq, eq_comm]
    | some c =>
      rw [patch_apply_of_nonempty (by
        rw [Memory.point_some q i b hq]
        exact Set.singleton_nonempty _)]
      simp [hq, eq_comm]

end Silmaril.Proofs.Machine.Memory.Footprint
