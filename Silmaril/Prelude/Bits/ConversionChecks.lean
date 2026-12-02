module

import Silmaril.Prelude.Bits.Checked.Thms

/-! Kernel conversion checks with fixed resource budgets. Both byte conversions
reuse octet-layout leaves; the list control explicitly decodes every bit.
`benchmarks/kernel-bits/conversions.py` sweeps sizes and records resource failures.
-/

namespace Silmaril.KBits.ConversionChecks
open Silmaril.KBits

set_option exponentiation.threshold 1000000
set_option maxRecDepth 100000

/-- Repeated nonuniform 16-octet blocks, without ignored high digits. -/
private def value (n : Nat) : Nat :=
  0x6D8B23F051A7C409E35A107F9258B6D0 * ((2 ^ (8 * n) - 1) / (2 ^ 128 - 1))

private def bytes (n : Nat) : KBytes := .leaf n (value n)

set_option maxHeartbeats 100 in
example : ofKBytes (bytes 4096) = leaf 32768 (value 4096) := rfl

set_option maxHeartbeats 100 in
example : (ofKBytes (bytes 4096)).toKBytes? = some (bytes 4096) := rfl

set_option maxHeartbeats 20000 in
/-- The same import via the public standard list view, on 64 bytes. -/
example : ofList ((bytes 64).toList.flatMap Packed.octetBits) = leaf 512 (value 64) := rfl

set_option maxHeartbeats 20000 in
/-- The same export after materializing and re-encoding the bit view. -/
example : (ofList (ofKBytes (bytes 64)).toList).toKBytes? = some (bytes 64) := rfl

end Silmaril.KBits.ConversionChecks
