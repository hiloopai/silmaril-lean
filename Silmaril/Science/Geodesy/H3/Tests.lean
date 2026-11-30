module

import Silmaril.Science.Geodesy.H3.Thms

namespace Silmaril.Science.Geodesy.H3

/-- The literal asserted by the upstream `setH3Index` test. -/
private def sourceCell : Index := 0x085184927fffffff

example : sourceCell.highBit = 0 ∧ sourceCell.mode = 1 ∧ sourceCell.reserved = 0 ∧
    sourceCell.resolution = 5 ∧ sourceCell.baseCell = 12 := by decide

example : ∀ i : Fin 15, sourceCell.digit i = if i.val < 5 then 1 else 7 := by decide

example : isValidCell sourceCell = true := by decide

-- Largest valid base and first invalid base.
example : isValidCell 0x080f3fffffffffff = true := by decide
example : isValidCell 0x080f5fffffffffff = false := by decide

-- Mutations of the top byte, plus active and unused digit failures.
example : isValidCell 0x885184927fffffff = false := by decide
example : isValidCell 0x095184927fffffff = false := by decide
example : isValidCell 0x105184927fffffff = false := by decide
example : isValidCell 0x08101fffffffffff = false := by decide
example : isValidCell 0x085184927ffffffe = false := by decide

-- Deleted paths: base 4 with [1] and base 97 with [0, 1].
example : isValidCell 0x081087ffffffffff = false := by decide
example : isValidCell 0x082c20ffffffffff = false := by decide
-- Base 97 with [0, 2, 1], and its all-zero path at resolution 15.
example : isValidCell 0x083c211fffffffff = true := by decide
example : isValidCell 0x08fc200000000000 = true := by decide

example : cellToParent sourceCell 3 = .ok 0x0831849fffffffff := rfl
example : cellToParent sourceCell 0 = .ok 0x08019fffffffffff := rfl
example : cellToParent sourceCell 5 = .ok sourceCell := rfl
example : cellToParent 0x083c211fffffffff 1 = .ok 0x081c23ffffffffff := rfl
example : cellToParent sourceCell 6 = .error .resolutionMismatch := rfl
example : cellToParent sourceCell (-1) = .error .resolutionDomain := rfl
example : cellToParent sourceCell 16 = .error .resolutionDomain := rfl
example : cellToParent 0x082c20ffffffffff 0 = .error .invalidCell := rfl

end Silmaril.Science.Geodesy.H3
