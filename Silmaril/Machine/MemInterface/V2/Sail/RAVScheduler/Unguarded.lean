module

public import Silmaril.Machine.MemInterface.V2.Sail.RAVScheduler.Workers

import Silmaril.Proofs.Machine.MemInterface.V2.Sail.RAVScheduler.Unguarded

/-! # An unsynchronized writer and reader -/

public section
namespace Silmaril.Machine.MemInterface.V2.Sail.RAVScheduler

open Silmaril.X86.MemoryModel.Tso RaceUB InfiniteScheduler

theorem naked_aligned :
    Aligned 0 2 naked (SchedulerRA.single 1 0) ravNaked :=
  Proofs.naked_aligned

/-- Real typed requests with a feasible latest read. Conflict checking
already detects the race at the offer. -/
theorem naked_sail :
    (∃ y v, Protocol.RARuns (raw 0) naked y (SchedulerRA.single 1 0)
      (Visible.events [storeTick, readTick]) v) ∧
    Fault (Protocol.schedule (raw 0)) id .conflict Protocol.step naked (SchedulerRA.single 1 0) :=
  Proofs.naked_sail

theorem naked_store :
    ∃ d, Turn 0 ravNaked storeTick d :=
  Proofs.naked_store

/-- Every possible write time stales the other thread. No alternative
clock choice can realize the designated successful two-turn word. -/
theorem naked_stale {d : Config PUnit} (go : Turn 0 ravNaked storeTick d) :
    SSA.RAV.RPoolFault (SSA.RAV.mach Nat) d.control d.mem ∧ ¬∃ e, Turn 0 d readTick e :=
  Proofs.naked_stale go

theorem naked_fault :
    SSA.RAV.outR (SSA.RAV.mach Nat) ravNaked.control ravNaked.mem = none :=
  Proofs.naked_fault

end Silmaril.Machine.MemInterface.V2.Sail.RAVScheduler
