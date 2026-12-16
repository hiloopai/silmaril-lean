module

public import Silmaril.Machine.MemInterface.V2.Sail.MixedScheduler.Safety
public import Silmaril.Machine.MemInterface.V2.Sail.MixedScheduler.Data
public import Silmaril.Machine.MemInterface.V2.Sail.MixedScheduler.Steps

import Silmaril.Proofs.Machine.MemInterface.V2.Sail.MixedScheduler.Replay

/-! # Finite mixed executions in both SSA machines
New proofs for Neel Krishnaswami’s *ssa-v2*. See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.MixedScheduler

open Silmaril.X86.MemoryModel.Tso RaceUB

variable {X : Type} [SSA.Nom.Nominal Nat X] {root : Nat} {q r : State X}
  {es : List (Action Nat)}

open SchedulerRA (agrees)
open SSA.RAModelBridge (Faults)

variable {c d : Source X} {B : Finset Nat} {u v : Mem}

/-- Replay the entire SC protocol word, including private lock steps, with the same pool and heap. -/
theorem replay (sched : Scheduled root q es r) (sc : Execution Protocol.step u es v)
    (start : site c = q.1.1) (wf : c.mem.WF) (res : SSA.Nom.supp c.mem.heap ⊆ c.known)
    (eq : agrees u c.mem.heap) (ok : Mapped c.mem.heap es ∨ ¬ Faults root c) :
    ∃ B d, Path root c es B d ∧ site d = r.1.1 ∧ agrees v d.mem.heap :=
  Proofs.replay sched sc start wf res eq ok

end Silmaril.Machine.MemInterface.V2.Sail.MixedScheduler
