module

import Silmaril.Machine.Memory.Footprint
import Silmaril.Prelude.Footprint.Interval
public meta import Silmaril.Machine.Memory.Footprint.Defs
public meta import Silmaril.Prelude.Footprint.Interval

namespace Silmaril.Machine.Memory.Footprint.Tests

open Silmaril.Machine Silmaril.PossibleString Silmaril.PossibleString.Footprint Silmaril.Footprint Silmaril.Interval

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
    Silmaril.PossibleString.Footprint.overwrite scope source.point target.point :=
  Memory.point_overwriteScope _ _
example : (Memory.patchDefined source target).point = Silmaril.PossibleString.Footprint.patch source.point target.point :=
  Memory.point_patchDefined _ _
example : (Memory.restrictScope scope target).point = restrict scope.cells target.point :=
  Memory.point_restrictScope _

-- The actual support of a memory is where it returns a byte: the canonical footprint.
example : (ofSupport source.point).cells = source.footprint := Memory.cells_ofSupport_point _
example : Deterministic (Memory.overwriteScope scope source target).point :=
  Memory.deterministic_point _
example : (1 : Nat) ∉ ofSupport source.point := by simp [source, Memory.point_ofReader]
example : (0 : Nat) ∈ ofSupport source.point := by simp [source, Memory.point_ofReader]

end Silmaril.Machine.Memory.Footprint.Tests
