module

public import Silmaril.Machine.MemInterface.V2.Sail.MixedScheduler.Buffer
public import Silmaril.Machine.MemInterface.V2.Sail.MixedScheduler.Replay

import Silmaril.Proofs.Machine.MemInterface.V2.Sail.MixedScheduler.Runs

/-! # Mixed scheduler observations on the three Sail memories
New proofs for Neel Krishnaswami’s *ssa-v2*. See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.MixedScheduler

open Silmaril.X86.MemoryModel.Tso RaceUB

variable {X : Type} [SSA.Nom.Nominal Nat X] {root : Nat} {q r : State X}
  {es : List (Action Nat)}

open SchedulerRA (agrees)
variable {c d : Source X} {u v : Mem} {b : RaceLadder.Model} {p : Policy} {B : Finset Nat}

/-- Neither race policy can reach a first racing offer. -/
theorem race_free : ¬ Race b p root q u :=
  Proofs.race_free

/-- SC, synchronized RA and the drained TSO profile agree on these observations. -/
theorem runs_iff : Runs b root q r u es v ↔ Runs .sc root q r u es v :=
  Proofs.runs_iff

/-- Race checking preserves SC behavior on every supported base. -/
theorem checked_iff : Checked b p root q r u es v ↔ Runs .sc root q r u es v :=
  Proofs.checked_iff

/-- Recover precisely the existing Sail protocol with race UB. -/
theorem protocol_iff : Protocol.Runs p (program root) q r u es v ↔ Checked b p root q r u es v :=
  Proofs.protocol_iff

/-- Replay any base run by actual mixed SSA turns. The source may start with old histories. -/
theorem runs (h : Runs b root q r u es v) (start : site c = q.1.1)
    (wf : c.mem.WF) (res : SSA.Nom.supp c.mem.heap ⊆ c.known) (eq : agrees u c.mem.heap)
    (ok : Mapped c.mem.heap es ∨ ¬ SSA.RAModelBridge.Faults root c) :
    ∃ B d, Path root c es B d ∧ SSA.RAModelBridge.Run root c B d ∧
      (SSA.Std.model Nat).Mt.PoolReaches c.pool c.mem.heap d.pool d.mem.heap ∧
      site d = r.1.1 ∧ agrees v d.mem.heap :=
  Proofs.runs h start wf res eq ok

/-- The acknowledged exit occurs in the RA bridge and the pinned scheduler tree. -/
theorem exit (path : Path root c es B d) {x : X} (done : d.pool.Done x) :
    SSA.RAModelBridge.Exits root c B x d ∧
      (SSA.Std.model Nat).Mt.withSched.Exits (SSA.run c.pool) c.mem.heap B x d.mem.heap :=
  Proofs.exit path done

/-- A stuck source pool after this prefix witnesses reachable blocking. -/
theorem blocked (path : Path root c es B d) (bad : (SSA.Std.model Nat).Mt.PoolStuck d.pool d.mem.heap) :
    (SSA.Std.model Nat).Mt.withSched.Blocked (SSA.run c.pool) c.mem.heap :=
  Proofs.blocked path bad

/-- A source check failure after the prefix overrides all RA outcomes and faults the pinned scheduler. -/
theorem fault (path : Path root c es B d) (bad : (SSA.Std.model Nat).Mt.PoolFault d.pool d.mem.heap) :
    SSA.RAModelBridge.out root c = none ∧
      (SSA.Std.model Nat).Mt.withSched.Faults (SSA.run c.pool) c.mem.heap :=
  Proofs.fault path bad

end Silmaril.Machine.MemInterface.V2.Sail.MixedScheduler
