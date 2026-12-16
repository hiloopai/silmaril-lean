module

public import Silmaril.Machine.MemInterface.V2.Sail.Bulk.SC.Defs
public import Silmaril.Machine.MemInterface.V2.Sail.Bulk.Thms
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.Bulk.SC.Replay

/-! # SC replay and mutex ownership -/

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.Bulk.SC

open Silmaril.X86.MemoryModel.Tso

variable {T : Type}

/-- Exactly the successful endpoints of the isolated Sail load/store sequence. -/
theorem execution_iff (policy : T → Mem → Policy) (t : T) (c : Call) (h u : Mem)
    (guard : Allowed (checked (policy t h) h) c) :
    execution t c h u ↔ (port policy).spec t c h = some (.ok c.dst, u) :=
  Proofs.execution_iff policy t c h u guard

/-- A completed move, copy or fill preserves all owners and publication state. -/
theorem locked_replay [DecidableEq T] (key : Nat) (policy : T → Joint T → Policy)
    (t : T) (c : Call) (s u : Joint T)
    (ok : (lockedPort key policy).spec t c s = some (.ok c.dst, u)) :
    s.2.owner key = some t ∧ u.2 = s.2 ∧ execution t c s.1 u.1 :=
  Proofs.locked_replay key policy t c s u ok

end Silmaril.Machine.MemInterface.V2.Sail.Bulk.SC
