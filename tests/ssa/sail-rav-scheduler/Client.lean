module

import Silmaril.Machine.MemInterface.V2.Sail.RAVScheduler.Thms

/-! Public clients for the two scheduler versions of Neel Krishnaswami's *ssa-v2*. -/

open Silmaril.Machine.MemInterface.V2.Sail
open RAVScheduler InfiniteScheduler

-- The same recursive program is race free on the raw graph and has a
-- divergent outcome even under the RAV scheduler's global fault override.
example (p : RaceUB.Policy) :
    ¬ RaceUB.Fault (RaceUB.Protocol.schedule (raw 0)) id p RaceUB.Protocol.step
      start (SchedulerRA.single 1 1) ∧
    ∃ O, SSA.RAV.outR (SSA.RAV.mach Nat) ravWorkers.control ravWorkers.mem = some O ∧ none ∈ O :=
  ⟨program_drf workers_protected _ p _, workers_out.2⟩

example (b : RaceLadder.Model) :
    SSA.RAV.RPoolDiverges (SSA.RAV.mach Nat) ravWorkers.control ravWorkers.mem ↔
      ∃ q k, q 0 = start ∧ RawRuns b 0 q k (SchedulerRA.single 1 1) :=
  diverges_iff points_closed workers_ready workers_aligned points_live points_productive b

-- Reflect an arbitrary concrete prefix without prescribing a schedule.
example (d : Config PUnit) (b : RaceLadder.Model) (p : RaceUB.Policy)
    (go : SSA.RAV.RPoolReaches (SSA.RAV.mach Nat) ravWorkers.control ravWorkers.mem d.control d.mem) :
    ∃ ts : List Tick, ∃ y v, Aligned 0 2 y v d ∧
      MixedScheduler.Checked b p 0 (annotate 2 start) (annotate 2 y)
        (SchedulerRA.single 1 1) (Visible.events ts) v := by
  obtain ⟨_, ts, y, v, _, path⟩ := reflect_reach points_closed workers_ready workers_aligned go
  exact ⟨ts, y, v, (endpoints path).2.1, path_checked workers_protected path⟩

-- Keep the memory, code and slot names. Change only the initial view of the lock.
example :
    ¬ SSA.RAV.RPoolFaults (SSA.RAV.mach Nat) ravWorkers.control ravWorkers.mem ∧
    SSA.RAV.RPoolFaults (SSA.RAV.mach Nat)
      (ravWorkers.pool, (SSA.RAV.Views.init .zero).setLock 2 .zero) ravWorkers.mem :=
  ⟨no_faults points_closed workers_ready workers_aligned, stale_mutex⟩

-- Even current initial views do not make the unguarded successful word portable.
example :
    (∃ y v, RaceUB.Protocol.RARuns (raw 0) naked y (SchedulerRA.single 1 0)
      (Visible.events [storeTick, readTick]) v) ∧
    ¬∃ d e, Turn 0 ravNaked storeTick d ∧ Turn 0 d readTick e := by
  refine ⟨naked_sail.1, ?_⟩
  rintro ⟨d, e, first, second⟩
  exact (naked_stale first).2 ⟨e, second⟩
