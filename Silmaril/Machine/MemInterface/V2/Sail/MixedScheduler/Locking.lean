module

public import Silmaril.Machine.MemInterface.V2.Sail.MixedScheduler.LockProtocol
public import Silmaril.Machine.MemInterface.V2.Sail.MixedScheduler.Contracts

import Silmaril.Proofs.Machine.MemInterface.V2.Sail.MixedScheduler.Locking

/-! # Two complete runs of the standard lock program
New proofs for Neel Krishnaswami’s *ssa-v2*. See `NOTICES/KrishnaswamiSSA`. -/

public section
namespace Silmaril.Machine.MemInterface.V2.Sail.MixedScheduler

open Silmaril.X86.MemoryModel.Tso RaceUB
open SSA.RAModelBridge (Step Run Exits)

/-- The parent reads zero if it enters first and one if the child enters first.
Allocation and free are source steps around a checked mixed Sail execution. -/
theorem locking_runs (first : Bool) :
    ∃ k j r B c d e, Step 0 lockStart {1} c ∧ SchedulerRA.agrees zeroByte c.mem.heap ∧
      (∀ b p, Checked b p 0 ((site c, deposit k), parent) r zeroByte (word k j first) oneByte) ∧
      r.2.status j = .joined ∧ Path 0 c (word k j first) B d ∧ site d = r.1.1 ∧
      SchedulerRA.agrees oneByte d.mem.heap ∧ Step 0 d ∅ e ∧ e.mem.heap = SSA.Heap.empty ∧
      Exits 0 lockStart ({1} ∪ B) (.num first.toNat) e ∧
      (SSA.Std.model Nat).Mt.withSched.Exits (SSA.run lockStart.pool) SSA.Heap.empty
        ({1} ∪ B) (.num first.toNat) SSA.Heap.empty :=
  Proofs.locking_runs first

end Silmaril.Machine.MemInterface.V2.Sail.MixedScheduler
