module

public import Silmaril.Machine.Memory.Footprint.Defs
import Silmaril.Prelude.PossibleString.Footprint.Point.Thms

public section
namespace Silmaril.Proofs.Machine.Memory.Footprint

open Silmaril.Machine Silmaril.PossibleString Silmaril.PossibleString.Footprint

variable {s : Footprint} {m : Memory} {i : Nat}

private theorem mem_point (m : Memory) (i : Nat) (x : UInt8) :
    x ∈ m.point i ↔ m.readByte? i = some x := (m.readByte?_iff i x).symm

theorem point_restrictScope' [DecidablePred (· ∈ s)] (m : Memory) :
    (Memory.restrictScope s m).point = restrict s.cells m.point := by
  funext i
  apply Set.ext
  intro x
  rw [mem_point (Memory.restrictScope s m) i x]
  by_cases h : i ∈ s
  · simp [Memory.restrictScope, h, mem_point]
  · simp [Memory.restrictScope, h, mem_point]

theorem point_eraseScope' [DecidablePred (· ∈ s)] (m : Memory) :
    (Memory.eraseScope s m).point = s.erase m.point := by
  funext i
  apply Set.ext
  intro x
  rw [mem_point (Memory.eraseScope s m) i x]
  by_cases h : i ∈ s
  · simp [Memory.eraseScope, h, mem_point]
  · simp [Memory.eraseScope, h, mem_point]

theorem point_overwriteScope' [DecidablePred (· ∈ s)] (q p : Memory) :
    (Memory.overwriteScope s q p).point = s.overwrite q.point p.point := by
  funext i
  apply Set.ext
  intro x
  rw [mem_point (Memory.overwriteScope s q p) i x]
  by_cases h : i ∈ s
  · simp [Memory.overwriteScope, h, mem_point]
  · simp [Memory.overwriteScope, h, mem_point]

theorem point_patchDefined' (q p : Memory) :
    (Memory.patchDefined q p).point = Footprint.patch q.point p.point := by
  funext i
  apply Set.ext
  intro x
  rw [mem_point (Memory.patchDefined q p) i x]
  cases hq : q.readByte? i <;> cases hp : p.readByte? i <;>
    simp [hq, hp, mem_point, Footprint.patch]

end Silmaril.Proofs.Machine.Memory.Footprint
