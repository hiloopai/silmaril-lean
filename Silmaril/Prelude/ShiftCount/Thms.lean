module

public import Silmaril.Prelude.ShiftCount.Defs
import Silmaril.Proofs.Prelude.ShiftCount

public section

namespace Silmaril.Prelude.ShiftCount

theorem increments_eq (s v : Nat) :
    increments s v = if v / radix s = 0 then 0 else 1 + increments s (v / radix s) :=
  Proofs.Prelude.ShiftCount.increments_eq s v

theorem increments_le_iff (s v k : Nat) : increments s v ≤ k ↔ v < radix s ^ (k + 1) :=
  Proofs.Prelude.ShiftCount.increments_le_iff s v k

end Silmaril.Prelude.ShiftCount
