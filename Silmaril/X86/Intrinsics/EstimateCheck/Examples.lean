module

import Silmaril.X86.Intrinsics.EstimateCheck.Thms

open Silmaril.X86.Intrinsics.Estimate Silmaril.Numeric.Ieee754

private def result (op : Op) (x : Binary32) := (eval op (representative op) x).value

-- Kernel-checked finite examples discharge the real accuracy premise.
example : admissible (.reciprocal .bits14) (-3) (result (.reciprocal .bits14) (-3)) :=
  check_sound _ _ _ (by decide +kernel)

example : admissible (.reciprocalSqrt .bits28) 2 (result (.reciprocalSqrt .bits28) 2) :=
  check_sound _ _ _ (by decide +kernel)

example : admissible .exp2 (-0.5) (result .exp2 (-0.5)) :=
  check_sound _ _ _ (by decide +kernel)

-- Squaring alone would also admit the wrong sign.
example : check (.reciprocalSqrt .bits14) (4 : Binary32) (-0.5) = false :=
  by decide +kernel

example : check (.reciprocal .legacy) (0 : Binary32) 0 = false ∧
    check .exp2 (⟨0x7fc00000⟩ : Binary32) 1 = false := by decide +kernel
