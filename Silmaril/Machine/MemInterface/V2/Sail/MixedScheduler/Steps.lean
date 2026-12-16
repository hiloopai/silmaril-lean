module

public import Silmaril.Machine.MemInterface.V2.Sail.MixedScheduler.Trace

import Silmaril.Proofs.Machine.MemInterface.V2.Sail.MixedScheduler.Steps

/-! # Synchronization, private names and scheduler erasure
New proofs for Neel Krishnaswami’s *ssa-v2*. See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.MixedScheduler

open Silmaril.X86.MemoryModel.Tso RaceUB

variable {X : Type} [SSA.Nom.Nominal Nat X] {root : Nat} {es : List (Action Nat)}

variable {c d : Source X} {B : Finset Nat} {a : Action Nat} {op : Sync Nat} {t : Nat} {z : Site X}

/-- Private lock ticks are real pool steps that leave the byte heap unchanged. -/
theorem silent_step (h : Local root (site c) t z) (res : SSA.Nom.supp c.mem.heap ⊆ c.known) :
    ∃ B d, site d = z ∧ Both root c B d ∧ d.mem.heap = c.mem.heap :=
  Proofs.silent_step h res

/-- Lifecycle and mutex effects update the source pool and its thread or lock views. -/
theorem sync_step (h : Issue root (site c) (.sync t op) z)
    (res : SSA.Nom.supp c.mem.heap ⊆ c.known) :
    ∃ B d, site d = z ∧ Turn root c (.sync t op) B d ∧ d.mem.heap = c.mem.heap :=
  Proofs.sync_step h res

/-- Except for acknowledgement of an ended thread, a turn takes a step in each source machine. -/
theorem turn_cases (h : Turn root c a B d) : Both root c B d ∨ (B = ∅ ∧ c = d) :=
  Proofs.turn_cases h

/-- The mixed word projects to an RA run and a pinned pool run with the same nominal exit. -/
theorem erase (path : Path root c es B d) :
    SSA.RAModelBridge.Run root c B d ∧
      (SSA.Std.model Nat).Mt.PoolReaches c.pool c.mem.heap d.pool d.mem.heap ∧
      ∀ x, d.pool.Done x → (SSA.Std.model Nat).Mt.PoolExits c.pool c.mem.heap B x d.mem.heap :=
  Proofs.erase path

end Silmaril.Machine.MemInterface.V2.Sail.MixedScheduler
