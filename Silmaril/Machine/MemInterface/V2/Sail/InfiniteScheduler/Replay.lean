module

public import Silmaril.Machine.MemInterface.V2.Sail.InfiniteScheduler.Memories
public import Silmaril.Machine.MemInterface.V2.Sail.InfiniteScheduler.Trace

import Silmaril.Proofs.Machine.MemInterface.V2.Sail.InfiniteScheduler.Replay

/-! # A single pair of infinite SSA executions
New proofs for Neel Krishnaswami’s *ssa-v2*. See `NOTICES/KrishnaswamiSSA`. -/

public section
namespace Silmaril.Machine.MemInterface.V2.Sail.InfiniteScheduler

open Silmaril.X86.MemoryModel.Tso RaceUB
open MixedScheduler (State Source Scheduled)
variable {X : Type} [SSA.Nom.Nominal Nat X] {root : Nat}
  {q : Nat → State X} {k : Nat → Tick} {m : Nat → Mem}

open MixedScheduler (site Both Path)
open SSA.RAModelBridge (Faults)
open SchedulerRA (agrees)
variable {c₀ : Source X} {c : Nat → Source X} {B : Nat → Finset Nat}

/-- Select each SSA successor from the current pool and history, preserving live bytes or fault freedom. -/
theorem replay {b : RaceLadder.Model} (h : Runs b root q k m)
    (start : site c₀ = (q 0).1.1) (eq : agrees (m 0) c₀.mem.heap)
    (wf : c₀.mem.WF) (res : SSA.Nom.supp c₀.mem.heap ⊆ c₀.known)
    (ok : Mapped c₀.mem.heap k ∨ ¬ Faults root c₀) :
    ∃ c B, c 0 = c₀ ∧ Linked root q k m c B :=
  Proofs.replay h start eq wf res ok

/-- Every finite cut of this very stream is a labelled path with its accumulated private names. -/
theorem source_prefix (h : Linked root q k m c B) (n : Nat) :
    Path root (c 0) (visible k n) (names B n) (c n) :=
  Proofs.source_prefix h n

end Silmaril.Machine.MemInterface.V2.Sail.InfiniteScheduler
