module

import Silmaril.Numeric.Graphics.Rotation.Thms

open Silmaril Silmaril.Numeric.Graphics Rotation

/-- Right-handed third of a turn about (1,1,1). -/
private def cycleQ : Quaternion ℚ := ⟨1/2, 1/2, 1/2, 1/2⟩

example : Quaternion.normSq cycleQ = 1 := by decide +kernel
example : (rotate? cycleQ ![2, 3, 5]).map (fun v => (v 0, v 1, v 2)) =
    some (5, 2, 3) := by decide +kernel
example : toMat3 cycleQ 0 1 = 1 ∧ toMat3 cycleQ 1 0 = 0 := by decide +kernel
example : (rotate? (⟨2, 0, 0, 0⟩ : Quaternion ℚ) ![1, 0, 0]).isNone := by decide +kernel
example : (inverse? (0 : Quaternion ℚ)).isNone := by decide +kernel
example : (inverse? (⟨0, 2, 0, 0⟩ : Quaternion ℚ)).map (·.imI) =
    some (-1/2) := by decide +kernel
