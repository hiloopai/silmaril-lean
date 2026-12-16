module

public import Silmaril.Machine.MemInterface.V2.Sail.RangeCSL.Thms
public import Silmaril.SSA.SeparationInstitution.Native.Thms
public import Silmaril.SSA.SeparationInstitution.Thms

/-! # Bulk calls as local processes, for use with shared invariants -/

@[expose] public section

namespace Silmaril.Machine.MemInterface.V2.Sail.RangeCSL.Process

open Silmaril.SSA.RangeCSL Silmaril.SSA.SeparationInstitution

abbrev resource (V : Type) := Native.resource (Heap V)

/-- Successful-call abstraction. Byte resources carry the data. The
shared component (for example a mutex bank) stays unchanged. -/
def call {V S : Type} (fresh : BitVec 8 → V) (p : Bulk.Policy) (c : Bulk.Call) :
    Process (resource V) S Bulk.Outcome where
  Control := Bool
  start := false
  exits done r := done = true ∧ r = .ok c.dst
  fault done _ w := done = false ∧ ¬ (Bulk.Allowed p c ∧ OwnsCall w c)
  step before s w done s' w' :=
    before = false ∧ done = true ∧ Bulk.Allowed p c ∧ OwnsCall w c ∧
      s' = s ∧ w' = after fresh c w

end Silmaril.Machine.MemInterface.V2.Sail.RangeCSL.Process
