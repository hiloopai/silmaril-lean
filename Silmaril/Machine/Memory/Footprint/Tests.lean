module

import Silmaril.Machine.Memory.Footprint
import Silmaril.Prelude.Footprint.Interval
public meta import Silmaril.Machine.Memory.Footprint.Defs
public meta import Silmaril.Prelude.Footprint.Interval

namespace Silmaril.Machine.Memory.Footprint.Tests

open Silmaril.Machine Silmaril.Cellwise Silmaril.Cellwise.Footprint Silmaril.Footprint Silmaril.Interval

/-- Target bytes at addresses 0, 1 and 2. -/
def target : Memory := Memory.ofReader (fun i => if i < 3 then some (UInt8.ofNat (10 + i)) else none)

/-- Source with a byte at address 0 and a hole at address 1. -/
def source : Memory := Memory.ofReader (fun i => if i = 0 then some 20 else none)

/-- The write scope `[0, 2)`; its membership is decided from the endpoints. -/
abbrev scope : Footprint := ofInterval ⟨0, 2⟩

#eval (Memory.restrictScope (single 0) target).readByte? 0
#eval (Memory.eraseScope (single 0) target).readByte? 0
#eval (Memory.overwriteScope scope source target).readByte? 1
#eval (Memory.patchDefined source target).readByte? 1

-- Overwrite copies the hole at 1; patch keeps the target byte there.
example : (Memory.overwriteScope scope source target).readByte? 1 = none := by decide
example : (Memory.patchDefined source target).readByte? 1 = some 11 := by decide
-- Both write address 0 and keep address 2.
example : (Memory.overwriteScope scope source target).readByte? 0 = some 20 := by decide
example : (Memory.patchDefined source target).readByte? 0 = some 20 := by decide
example : (Memory.overwriteScope scope source target).readByte? 2 = some 12 := by decide
-- Restricting and erasing a scope that contains address zero.
example : (Memory.restrictScope (single 0) target).readByte? 0 = some 10 := by decide
example : (Memory.restrictScope (single 0) target).readByte? 1 = none := by decide
example : (Memory.eraseScope (single 0) target).readByte? 0 = none := by decide

-- Under the canonical embedding the executable results are the set-valued operations.
example : (Memory.overwriteScope scope source target).point =
    Silmaril.Cellwise.Footprint.overwrite scope source.point target.point :=
  Memory.point_overwriteScope _ _
example : (Memory.patchDefined source target).point = Silmaril.Cellwise.Footprint.patch source.point target.point :=
  Memory.point_patchDefined _ _
example : (Memory.restrictScope scope target).point = restrict scope.cells target.point :=
  Memory.point_restrictScope _

-- The actual support of a memory is where it returns a byte: the canonical footprint.
example : (ofSupport source.point).cells = source.footprint := Memory.cells_ofSupport_point _
example : Deterministic (Memory.overwriteScope scope source target).point :=
  Memory.deterministic_point _
example : (1 : Nat) ∉ ofSupport source.point := by simp [source, Memory.point_ofReader]
example : (0 : Nat) ∈ ofSupport source.point := by simp [source, Memory.point_ofReader]

example : ExactSupport (ofInterval ⟨0, 3⟩) target.point := by
  apply Silmaril.Footprint.ext
  intro i
  rw [Memory.mem_ofSupport_point]
  simp [target, Silmaril.Interval.mem_iff]

-- A stored zero is present. The interior hole at 1 is not.
def sparse : Memory := Memory.ofReader (fun i => if i = 0 ∨ i = 2 then some 0 else none)

theorem sparse_support : ofSupport sparse.point = single 0 ⊔ single 2 := by
  apply Silmaril.Footprint.ext
  intro i
  rw [Memory.mem_ofSupport_point]
  simp [sparse]

example : ExactSupport (single 0 ⊔ single 2) sparse.point := sparse_support

-- An upper bound allows the interior hole, but coverage fails there.
theorem sparse_bound : MaxSupport (ofInterval ⟨0, 3⟩) sparse.point := by
  rw [MaxSupport, sparse_support, sup_le_iff, single_le_iff, single_le_iff]
  decide

example : sparse.footprint.Finite := sparse_bound.finiteSupport (finite_ofInterval _)

example : ¬ MinSupport (ofInterval ⟨0, 3⟩) sparse.point := by
  intro h
  have h1 : 1 ∈ ofSupport sparse.point := h (by decide : 1 ∈ ofInterval ⟨0, 3⟩)
  rw [sparse_support] at h1
  simp at h1

-- Coverage alone misses the extra byte at 2.
example : ExactSupportOn (single 0).cells sparse.point := by
  apply (minSupport_iff_exactSupportOn _ _).mp
  rw [MinSupport, sparse_support]
  exact le_sup_left

example : ¬ ExactSupport (single 0) sparse.point := by
  intro h
  have h2 : 2 ∈ ofSupport sparse.point := by rw [sparse_support]; simp
  rw [show ofSupport sparse.point = single 0 from h] at h2
  simp at h2

example (u : Uninit) : u.freeze.toUninit = u := u.toUninit_freeze

-- Unlike the Uninit round trip, this one can strictly widen byte choices
-- (see strictOverapprox_not_reverse in Uninit.Thms), but not support.
example (n : Nondet) : n.toUninit.freeze.footprint = n.footprint := by simp

example (n : Nondet) (F : Footprint) :
    ExactSupport F n.toUninit.freeze.point ↔ ExactSupport F n.point := by
  simp only [ExactSupport, Uninit.freeze_point, Nondet.ofSupport_toUninit]

end Silmaril.Machine.Memory.Footprint.Tests
