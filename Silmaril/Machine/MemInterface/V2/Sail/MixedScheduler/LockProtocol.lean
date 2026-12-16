module

public import Silmaril.Machine.MemInterface.V2.Sail.MixedScheduler.LockWord

import Silmaril.Proofs.Machine.MemInterface.V2.Sail.MixedScheduler.LockProtocol

/-! # Two orders of the byte mutex
New proofs for Neel Krishnaswami’s *ssa-v2*. See `NOTICES/KrishnaswamiSSA`. -/

public section
namespace Silmaril.Machine.MemInterface.V2.Sail.MixedScheduler

open Silmaril.X86.MemoryModel.Tso RaceUB

/-- The byte permission returns to the mutex after each critical section. -/
theorem word_permissions (k j : Nat) (first : Bool) :
    Execution Transfer (deposit k) (word k j first) (deposit k) :=
  Proofs.word_permissions k j first

/-- The parent remains active and joins the child after its finish. -/
theorem word_lifecycle (k j : Nat) (first : Bool) (fresh : j ≠ 0) :
    ∃ y, Execution Ready parent (word k j first) y ∧ y.status 0 = .active ∧ y.status j = .joined :=
  Proofs.word_lifecycle k j first fresh

/-- The byte starts at zero and ends at one in either order. -/
theorem word_bytes (k j : Nat) (first : Bool) :
    Execution Protocol.step zeroByte (word k j first) oneByte :=
  Proofs.word_bytes k j first

end Silmaril.Machine.MemInterface.V2.Sail.MixedScheduler
