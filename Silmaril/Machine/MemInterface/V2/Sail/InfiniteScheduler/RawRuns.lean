module

public import Silmaril.Machine.MemInterface.V2.Sail.InfiniteScheduler.Streams
public import Silmaril.Machine.MemInterface.V2.Sail.InfiniteScheduler.Entry

import Silmaril.Proofs.Machine.MemInterface.V2.Sail.InfiniteScheduler.RawRuns

/-! # Infinite raw executions
New proofs for Neel Krishnaswami’s *ssa-v2*. See `NOTICES/KrishnaswamiSSA`. -/

public section
namespace Silmaril.Machine.MemInterface.V2.Sail.InfiniteScheduler

open Silmaril.X86.MemoryModel.Tso RaceUB
open MixedScheduler (State Source Scheduled)
variable {X : Type} [SSA.Nom.Nominal Nat X] {root : Nat}
  {q : Nat → State X} {k : Nat → Tick} {m : Nat → Mem}

variable {b : RaceLadder.Model} {u : Mem} {lock : Nat} {s : Nat → RawState X}

/-- Recover all observations from actual machine states with no projections supplied. -/
theorem project (ctl : ControlPath root q k) :
    Feasible b u k ↔ ∃ m, m 0 = u ∧ Runs b root q k m :=
  Proofs.project ctl

/-- Raw weak executions coincide with coherent annotated SC executions under the syntax invariant. -/
theorem raw_iff (inv : Invariant root lock (s 0)) :
    RawRuns b root s k u ↔ ∃ m, m 0 = u ∧ Runs .sc root (fun n => annotate lock (s n)) k m :=
  Proofs.raw_iff inv

/-- At any fresh address the pinned lock program admits no infinite mixed run on any base. -/
theorem prog2_no_infinite {a : Nat} (ne : a ≠ 0) {s : Nat → RawState (SSA.Val Nat)}
    (init : (s 0).1 = MixedScheduler.site (allocated a)) :
    ¬ RawRuns b 0 s k (SchedulerRA.single a 0) :=
  Proofs.prog2_no_infinite ne init

end Silmaril.Machine.MemInterface.V2.Sail.InfiniteScheduler
