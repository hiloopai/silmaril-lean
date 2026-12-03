module

public import Silmaril.Machine.Memory.Footprint.Defs
import Silmaril.Prelude.PossibleString.Footprint.Point.Thms

/-! Proofs for `Silmaril.Machine.Memory.Footprint.Thms`. -/

public section

namespace Silmaril.Proofs.Machine.Memory.Footprint

open Silmaril.Machine Silmaril.PossibleString Silmaril.PossibleString.Footprint

variable {s : Footprint} {m : Memory} {i : Nat}

private theorem point_eq (m : Memory) (i : Nat) : m.point i = {x | m i = some x} := by
  cases h : m i
  · rw [Memory.point_none m i h]; ext x; simp
  · rw [Memory.point_some m i _ h]; ext x; simp [eq_comm]

theorem point_deterministic' (m : Memory) : Deterministic m.point := fun i x hx y hy => by
  rw [point_eq] at hx hy
  exact Option.some_injective _ (hx.symm.trans hy)

theorem mem_ofSupport_point' : i ∈ ofSupport m.point ↔ (m i).isSome := by
  rw [mem_ofSupport, point_eq]
  cases h : m i <;> simp

theorem point_restrictScope' [DecidablePred (· ∈ s)] (m : Memory) :
    (Memory.restrictScope s m).point = restrict s.cells m.point := funext fun i => by
  by_cases h : i ∈ s
  · rw [restrict_apply_of_mem h, point_eq, point_eq]; simp [Memory.restrictScope, h]
  · rw [restrict_apply_of_not_mem h, point_eq]; ext x; simp [Memory.restrictScope, h]

theorem point_eraseScope' [DecidablePred (· ∈ s)] (m : Memory) :
    (Memory.eraseScope s m).point = s.erase m.point := funext fun i => by
  by_cases h : i ∈ s
  · rw [erase_apply_of_mem h, point_eq]; ext x; simp [Memory.eraseScope, h]
  · rw [erase_apply_of_not_mem h, point_eq, point_eq]; simp [Memory.eraseScope, h]

theorem point_overwriteScope' [DecidablePred (· ∈ s)] (q p : Memory) :
    (Memory.overwriteScope s q p).point = s.overwrite q.point p.point := funext fun i => by
  by_cases h : i ∈ s
  · rw [overwrite_apply_of_mem h, point_eq, point_eq]; simp [Memory.overwriteScope, h]
  · rw [overwrite_apply_of_not_mem h, point_eq, point_eq]; simp [Memory.overwriteScope, h]

theorem point_patch' (q p : Memory) :
    (Memory.patch q p).point = Footprint.patch q.point p.point := funext fun i => by
  cases hq : q i
  · rw [patch_apply_hole (Memory.point_none q i hq), point_eq, point_eq]
    simp [Memory.patch, hq]
  · rw [patch_apply_of_nonempty (by rw [Memory.point_some q i _ hq]; exact Set.singleton_nonempty _),
      point_eq, point_eq]
    simp [Memory.patch, hq]

end Silmaril.Proofs.Machine.Memory.Footprint
