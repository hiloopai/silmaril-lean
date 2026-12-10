module

import Silmaril.X86.Intrinsics.Estimate.Thms

open Silmaril.X86.Intrinsics Silmaril.Numeric.Ieee754

-- A legacy negative subnormal acts as negative zero, with no exceptions.
example : (Estimate.eval (.reciprocal .legacy) id (⟨0x80000001⟩ : Binary32)).value.bits =
    0xff800000 ∧
    (Estimate.eval (.reciprocal .legacy) id (⟨0x80000001⟩ : Binary32)).flags = Flags.empty :=
  by decide +kernel

-- Power-of-two cases bypass even a deliberately wrong candidate.
example : (Estimate.eval (.reciprocalSqrt .bits14) id (4 : Binary32)).value.bits =
    0x3f000000 ∧ (Estimate.eval .exp2 id (-2 : Binary32)).value.bits = 0x3e800000 :=
  by decide +kernel

-- Ordinary 1/3, using the mathematical representative.
example : (Estimate.eval (.reciprocal .bits14) (Estimate.inverseCandidate false)
    (3 : Binary32)).value.bits = 0x3eaaaaab := by decide +kernel

-- Lane zero divides by zero. The negative argument in lane one is inactive.
private def mixed := Estimate.run (FP.ps .zmm) (.reciprocalSqrt .bits28)
  id 0 0xbf80000000000000 0x1234567800000000 .packed (.merge 1)

example : mixed.value = 0x123456787f800000 ∧
    mixed.raised = Flags.singleton .divisionByZero := by decide +kernel

example : (Estimate.eval (.reciprocalSqrt .bits28) id (-1 : Binary32)).flags =
    Flags.singleton .invalidOperation := by decide +kernel
