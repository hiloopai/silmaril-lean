module

public import Silmaril.Machine.MemInterface.V2.Sail.MixedScheduler.Trace

import Silmaril.Proofs.Machine.MemInterface.V2.Sail.MixedScheduler.Data

/-! # Realizing a byte access from an arbitrary well-formed SSA history
New proofs for Neel Krishnaswami’s *ssa-v2*. See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.MixedScheduler

open Silmaril.X86.MemoryModel.Tso RaceUB

variable {X : Type} [SSA.Nom.Nominal Nat X] {root : Nat}

open SSA.RAModelBridge (Access)
open SchedulerRA (value agrees mapped)

variable {c : Source X} {e : XEvent Nat} {σ : SSA.RAModelBridge.Scheduler Nat X} {u v : Mem}

/-- An unmapped pending access would fault in the source pool. -/
theorem mapped_of_safe (node : SchedulerRA.Issue root c.pool e σ)
    (safe : ¬ SSA.RAModelBridge.Fault root c) : mapped c.mem.heap e :=
  Proofs.mapped_of_safe node safe

/-- Realize the SC byte and reply by a latest read or a fresh write, without extending heap support. -/
theorem data_step (h : SchedulerRA.Issue root c.pool e σ) (sc : SCStep u e v)
    (wf : c.mem.WF) (eq : agrees u c.mem.heap) (ok : mapped c.mem.heap e) :
    ∃ d, site d = ⟨σ, c.known⟩ ∧ Turn root c (.mem e) ∅ d ∧ agrees v d.mem.heap ∧
      d.mem.heap.dom = c.mem.heap.dom ∧ SSA.Nom.supp (𝔸 := Nat) d.mem.heap ⊆ SSA.Nom.supp c.mem.heap :=
  Proofs.data_step h sc wf eq ok

end Silmaril.Machine.MemInterface.V2.Sail.MixedScheduler
