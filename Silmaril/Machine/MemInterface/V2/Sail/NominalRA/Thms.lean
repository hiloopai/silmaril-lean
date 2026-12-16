module

public import Silmaril.Machine.MemInterface.V2.Sail.NominalRA.Defs
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.NominalRA.Simulation
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.NominalRA.Recovery

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.NominalRA

open Silmaril.X86.MemoryModel.Tso

variable {T Q : Type} [DecidableEq T] {keys : Finset (Name T)} {m u v : Mem}
    {w : Store T} {s : RA.State T} {es : List (XEvent T)}
    {P : Control.Program V2.X86.x86Interface T Q} {q q' : Q}

/-- On the declared cells, preserve actual load replies, stores and the
modification-order maximum. Off-table bytes are unchanged. -/
theorem execution (h : Execution RA.Step (RA.initial m) es s)
    (ok : ∀ e ∈ es, allows keys e) :
    ∃ w, Execution step (initial keys m) es w ∧ observes keys m w (RA.finalMem s) :=
  Proofs.execution h ok

theorem observes_unique (hu : observes keys m w u) (hv : observes keys m w v) : u = v :=
  Proofs.observes_unique hu hv

/-- Keep the *same* control path endpoints and reply-bearing word while
changing the underlying machine to Neel Krishnaswami's `SSA.raMachine`. -/
theorem of_ra (h : RA.Runs P q q' m es u) (ok : ∀ e ∈ es, allows keys e) :
    Visible.Runs P.schedule q es q' ∧
      ∃ w, Execution step (initial keys m) es w ∧ observes keys m w u := by
  obtain ⟨ctrl, s, run, rfl⟩ := (RA.runs_iff ..).mp h
  exact ⟨ctrl, execution run ok⟩

theorem of_tso (h : Visible.Runs (P.run Control.tso XFlush) (q, xembed m) es (q', xembed u))
    (ok : ∀ e ∈ es, allows keys e) :
    Visible.Runs P.schedule q es q' ∧
      ∃ w, Execution step (initial keys m) es w ∧ observes keys m w u :=
  of_ra (RA.of_tso h (fun _ => rfl)) ok

theorem of_sc (h : Visible.Runs (P.run Control.sc Control.noEnv) (q, m) es (q', u))
    (ok : ∀ e ∈ es, allows keys e) :
    Visible.Runs P.schedule q es q' ∧
      ∃ w, Execution step (initial keys m) es w ∧ observes keys m w u :=
  of_ra (RA.of_sc h) ok

open BlockBridge

/-- The two-zero return from typed SSA blocks has an actual nominal
machine execution in which both writes appear in the final heap. -/
theorem store_buffering :
    evaluates SB.start SB.word SB.zeros ∧
      ∃ w, Execution step (initial sbKeys Litmus.zeroMem) SB.word w ∧
        observes sbKeys Litmus.zeroMem w SB.finalHeap := by
  obtain ⟨q', run, done⟩ := SB.tso_allowed
  obtain ⟨ctrl, memory⟩ := of_tso (keys := sbKeys) run (by
    simp [SB.word, Litmus.sbLeft, Litmus.sbRight, allows, sbKeys])
  exact ⟨(schedule_iff ..).mp ⟨q', ctrl, done⟩, memory⟩

/-- Address-dependent, strictly increasing renaming turns local freshness
into global freshness. The final nominal observation is preserved. -/
theorem recover (run : Execution step (initial keys m) es w) (ok : ∀ e ∈ es, allows keys e) :
    ∃ s, Execution RA.Step (RA.initial m) es s ∧ observes keys m w (RA.finalMem s) :=
  Proofs.recover run ok

/-- Equivalence of finite words and entire partial heaps. This does not
identify numerical timestamps or include allocation and synchronization. -/
theorem execution_iff (ok : ∀ e ∈ es, allows keys e) :
    (∃ s, Execution RA.Step (RA.initial m) es s ∧ RA.finalMem s = u) ↔
      ∃ w, Execution step (initial keys m) es w ∧ observes keys m w u := by
  refine ⟨fun ⟨_, h, eq⟩ => eq ▸ execution h ok, fun ⟨_, h, obs⟩ => ?_⟩
  obtain ⟨s, run, last⟩ := recover h ok
  exact ⟨s, run, observes_unique last obs⟩

/-- Keep both control endpoints and every returned byte on the same schedule. -/
theorem runs_iff (ok : ∀ e ∈ es, allows keys e) :
    RA.Runs P q q' m es u ↔ Visible.Runs P.schedule q es q' ∧
      ∃ w, Execution step (initial keys m) es w ∧ observes keys m w u := by
  rw [RA.runs_iff, execution_iff ok]

end Silmaril.Machine.MemInterface.V2.Sail.NominalRA
