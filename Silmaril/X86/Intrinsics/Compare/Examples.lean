module

import Silmaril.X86.Intrinsics.Compare.Thms

open Silmaril.X86.Intrinsics Silmaril.Numeric.Ieee754

private theorem ps : FP 128 .binary32 := FP.ps .xmm
private def qnan := 0x7fc00042#128
private def snan := 0x7f800007#128

-- A signaling NaN in operand two passes through unchanged.
example : (ps.minMax false 0 snan).value = snan ∧
    (ps.minMax false 0 snan).raised.invalidOperation := by decide +kernel

example : (ps.minMax true 0 0x80000000).value = 0x80000000 := by decide +kernel

-- Code 8 is unordered-or-equal. The legacy three-bit code is ordered equal.
example : (ps.cmp false 8 qnan 0 .scalar).value = 0xffffffff ∧
    (ps.cmp true 8 qnan 0 .scalar).value = 0 := by decide +kernel

-- Bit four changes signaling. A masked-off NaN cannot raise invalid.
example : (ps.cmpK 0 qnan 0).raised = Flags.empty ∧
    (ps.cmpK 16 qnan 0).raised.invalidOperation ∧
    (ps.cmpK 16 qnan 0 .packed (.merge 10)).raised = Flags.empty ∧
    (ps.cmpK 16 qnan 0 .packed (.merge 10)).value = 10 := by decide +kernel

example : (ps.cmpK 15 snan 0 .scalar .all true).value = 1 := by decide +kernel

example : (ps.classK 32 0x80000001).value = 1 ∧
    (ps.classK 64 0x80000001).value = 1 ∧
    (ps.classK 128 snan).raised = Flags.empty := by decide +kernel
