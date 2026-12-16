module

public import Silmaril.Machine.MemInterface.V2.Sail.MixedScheduler.Buffer
public import Silmaril.Machine.MemInterface.V2.Sail.MixedScheduler.Replay

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.MixedScheduler.Proofs

open Silmaril.X86.MemoryModel.Tso RaceUB

variable {X : Type} [SSA.Nom.Nominal Nat X] {root : Nat} {q r : State X}
  {es : List (Action Nat)}

open SchedulerRA (agrees)
variable {c d : Source X} {u v : Mem} {b : RaceLadder.Model} {p : Policy} {B : Finset Nat}

theorem race_free : ¬ Race b p root q u := by
  cases b <;> exact no_fault _ _ _

theorem runs_iff : Runs b root q r u es v ↔ Runs .sc root q r u es v := by
  cases b with
  | sc => rfl
  | ra => exact Protocol.ra_iff_sc_of_no_fault (no_fault _ _ _)
  | tso => exact ⟨fun h => ⟨h.1, tso_replay h.1 h.2⟩, fun h => ⟨h.1, tso_embed h.2⟩⟩

theorem checked_iff : Checked b p root q r u es v ↔ Runs .sc root q r u es v := by
  exact ⟨fun h => runs_iff.mp (h.resolve_left race_free).2,
    fun h => .inr ⟨clean_word h.1 p, runs_iff.mpr h⟩⟩

theorem protocol_iff : Protocol.Runs p (program root) q r u es v ↔ Checked b p root q r u es v := by
  rw [checked_iff]
  constructor
  · intro h
    obtain ⟨sched, _, _, exec, rfl⟩ := h.resolve_left (no_fault _ _ _)
    exact ⟨sched, exec⟩
  · intro h
    exact accepts_of_execution id h.1 h.2

theorem runs (h : Runs b root q r u es v) (start : site c = q.1.1)
    (wf : c.mem.WF) (res : SSA.Nom.supp c.mem.heap ⊆ c.known) (eq : agrees u c.mem.heap)
    (ok : Mapped c.mem.heap es ∨ ¬ SSA.RAModelBridge.Faults root c) :
    ∃ B d, Path root c es B d ∧ SSA.RAModelBridge.Run root c B d ∧
      (SSA.Std.model Nat).Mt.PoolReaches c.pool c.mem.heap d.pool d.mem.heap ∧
      site d = r.1.1 ∧ agrees v d.mem.heap := by
  obtain ⟨sched, exec⟩ := runs_iff.mp h
  obtain ⟨B, d, path, out⟩ := replay sched exec start wf res eq ok
  exact ⟨B, d, path, (erase path).1, (erase path).2.1, out⟩

theorem exit (path : Path root c es B d) {x : X} (done : d.pool.Done x) :
    SSA.RAModelBridge.Exits root c B x d ∧
      (SSA.Std.model Nat).Mt.withSched.Exits (SSA.run c.pool) c.mem.heap B x d.mem.heap := by
  obtain ⟨run, _, ex⟩ := erase path
  exact ⟨⟨run, done⟩, SSA.Machine.exits_of_poolExits (ex x done)⟩

theorem blocked (path : Path root c es B d) (bad : (SSA.Std.model Nat).Mt.PoolStuck d.pool d.mem.heap) :
    (SSA.Std.model Nat).Mt.withSched.Blocked (SSA.run c.pool) c.mem.heap := by
  exact (SSA.Machine.blocked_run_iff SSA.Std.mt_equivariant).mpr ⟨_, _, (erase path).2.1, bad⟩

theorem fault (path : Path root c es B d) (bad : (SSA.Std.model Nat).Mt.PoolFault d.pool d.mem.heap) :
    SSA.RAModelBridge.out root c = none ∧
      (SSA.Std.model Nat).Mt.withSched.Faults (SSA.run c.pool) c.mem.heap := by
  have reach : SSA.RAModelBridge.Faults root c := ⟨_, d, (erase path).1, .inl bad⟩
  exact ⟨by rw [SSA.RAModelBridge.out, ite_eq_left reach],
    (SSA.Machine.faults_run_iff SSA.Std.mt_equivariant).mpr ⟨_, _, (erase path).2.1, bad⟩⟩

end Silmaril.Machine.MemInterface.V2.Sail.MixedScheduler.Proofs
