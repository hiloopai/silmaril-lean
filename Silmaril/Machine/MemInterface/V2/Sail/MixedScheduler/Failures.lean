module

public import Silmaril.Machine.MemInterface.V2.Sail.MixedScheduler.Pending
public import Silmaril.Machine.MemInterface.V2.Sail.MixedScheduler.Probe

import Silmaril.Proofs.Machine.MemInterface.V2.Sail.MixedScheduler.Failures

/-! # A blocked reacquisition and a faulting destruction
New proofs for Neel Krishnaswami’s *ssa-v2*. See `NOTICES/KrishnaswamiSSA`. -/

public section
namespace Silmaril.Machine.MemInterface.V2.Sail.MixedScheduler

open RaceUB
open _root_.SSA (St Thr)

/-- Both regions execute one checked acquisition. Reacquiring deadlocks this pool.
Destroying the held lock instead faults the source and overrides its RA observations. -/
theorem bad_lock (destroy : Bool) :
    ∃ r d, (∀ b p, Checked b p 0 ((site (probeStart destroy), deposit 2), parent) r
      (fun _ => none) [.sync 0 (.acquire 2)] (fun _ => none)) ∧
      Path 0 (probeStart destroy) [.sync 0 (.acquire 2)] ∅ d ∧ site d = r.1.1 ∧
      Protocol.next r.2 0 (.acquire 2) = none ∧
      (if destroy then (SSA.Std.model Nat).Mt.PoolFault d.pool d.mem.heap ∧
         SSA.RAModelBridge.out 0 (probeStart destroy) = none ∧
         (SSA.Std.model Nat).Mt.withSched.Faults (SSA.run (probeStart destroy).pool) SSA.Heap.empty
       else (SSA.Std.model Nat).Mt.PoolStuck d.pool d.mem.heap ∧
         (SSA.Std.model Nat).Mt.withSched.Blocked (SSA.run (probeStart destroy).pool) SSA.Heap.empty) :=
  Proofs.bad_lock destroy

end Silmaril.Machine.MemInterface.V2.Sail.MixedScheduler
