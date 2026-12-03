module

import Silmaril.Prelude.PossibleString.Footprint.Exec
import Silmaril.Prelude.PossibleString.Footprint.Interval

namespace Silmaril.PossibleString.Footprint.Exec.Tests

open Silmaril.PossibleString Silmaril.PossibleString.Footprint

/-- Target bytes at addresses 0, 1 and 2. -/
def target : Nat → Option UInt8 := fun i => if i < 3 then some (UInt8.ofNat (10 + i)) else none

/-- Source with a byte at address 0 and a hole at address 1. -/
def source : Nat → Option UInt8 := fun i => if i = 0 then some 20 else none

/-- The write scope `[0, 2)`; its membership is decided from the endpoints. -/
abbrev scope : Footprint := ofInterval ⟨0, 2⟩

-- Overwrite copies the hole at 1; patch keeps the target byte there.
example : overwriteReader scope source target 1 = none := by decide
example : patchReader source target 1 = some 11 := by decide
-- Both write address 0 and keep address 2.
example : overwriteReader scope source target 0 = some 20 := by decide
example : patchReader source target 0 = some 20 := by decide
example : overwriteReader scope source target 2 = some 12 := by decide
-- Restricting and erasing a scope that contains address zero.
example : restrictReader (single 0) target 0 = some 10 := by decide
example : restrictReader (single 0) target 1 = none := by decide
example : eraseReader (single 0) target 0 = none := by decide

-- The executable results have the set-valued meaning of the `Point` operations.
example : ofReader (overwriteReader scope source target) =
    scope.overwrite (ofReader source) (ofReader target) :=
  ofReader_overwriteReader _ _
example : ofReader (patchReader source target) = patch (ofReader source) (ofReader target) :=
  ofReader_patchReader _ _

-- The actual support of a reader is where it returns a value.
example : (1 : Nat) ∉ ofSupport (ofReader source) := by simp [source]
example : (0 : Nat) ∈ ofSupport (ofReader source) := by simp [source]

end Silmaril.PossibleString.Footprint.Exec.Tests
