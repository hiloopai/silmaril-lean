module

public import Silmaril.Machine.MemInterface.V2.Sail.InfiniteScheduler.RawRuns
public import Silmaril.Machine.MemInterface.V2.Sail.InfiniteScheduler.Loop

import Silmaril.Proofs.Machine.MemInterface.V2.Sail.InfiniteScheduler.Alternating

/-! # A genuine periodic execution
New proofs for Neel Krishnaswami’s *ssa-v2*. See `NOTICES/KrishnaswamiSSA`. -/

public section
namespace Silmaril.Machine.MemInterface.V2.Sail.InfiniteScheduler

open _root_.SSA _root_.SSA.Ref
open RaceUB
open MixedScheduler (Site site)

/-- Assemble one raw schedule with alternating parent and child critical sections. -/
theorem alternating_control : ∃ q : Nat → RawState PUnit, q 0 = start ∧
    ∀ n, (Protocol.schedule (raw 0)).Tr (q n) (alternating n) (q (n + 1)) :=
  Proofs.alternating_control

/-- Every typed store writes the same byte. -/
theorem alternating_memory : Follows Protocol.step alternating (fun _ => SchedulerRA.single 1 1) :=
  Proofs.alternating_memory

/-- One path through the two recursive workers works on every base and projects to both source machines. -/
theorem workers_run :
    ∃ q c B, q 0 = start ∧ c 0 = workers ∧
      (∀ b, RawRuns b 0 q alternating (SchedulerRA.single 1 1)) ∧
      (∀ b p, Checked b p 0 (fun n => annotate 2 (q n)) alternating (fun _ => SchedulerRA.single 1 1)) ∧
      Linked 0 (fun n => annotate 2 (q n)) alternating (fun _ => SchedulerRA.single 1 1) c B ∧
      SSA.RAModelBridge.Diverges 0 workers ∧
      (SSA.Std.model Nat).Mt.withSched.Diverges (SSA.run workers.pool) workers.mem.heap :=
  Proofs.workers_run

end Silmaril.Machine.MemInterface.V2.Sail.InfiniteScheduler
