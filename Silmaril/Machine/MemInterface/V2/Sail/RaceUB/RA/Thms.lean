module

public import Silmaril.Machine.MemInterface.V2.Sail.RaceUB.RA.Defs
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.RaceUB.RA.Replay
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.RaceUB.RA.Embedding

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.RaceUB

open Silmaril.X86.MemoryModel.Tso

variable {T Q : Type} [DecidableEq T] {m u : Mem}

/-- Clean RA words execute in exactly their issue order on the SC byte heap,
with identical returned bytes and final partial memory. -/
theorem ra_replay {es : List (XEvent T)} {s : RA.State T}
    (run : Execution RA.Step (RA.initial m) es s)
    (ok : clean .conflict [] (es.map Action.mem) = true) :
    Execution SCStep m es (RA.finalMem s) :=
  Proofs.ra_replay run ok

variable {P : Control.Program V2.X86.x86Interface T Q} {q q' : Q} {es : List (XEvent T)}

/-- Every typed Sail RA observation is allowed under plain conflict-UB. -/
theorem of_ra (run : RA.Runs P q q' m es u) : Runs .conflict P q q' m es u :=
  Proofs.of_ra run

/-- DRF–SC with a condition only on reachable SC prefixes of this program.
Both directions preserve the whole visible word and the endpoints. -/
theorem ra_iff_sc_of_no_fault (h : ¬ Fault P.schedule Action.mem .conflict SCStep q m) :
    RA.Runs P q q' m es u ↔
      Visible.Runs (P.run Control.sc Control.noEnv) (q, m) es (q', u) :=
  ⟨fun run => (runs_iff_of_no_fault h).mp (of_ra run), RA.of_sc⟩

namespace Protocol

/-- Replay a clean ordinary access when views track just the chosen data
bytes. Every byte in the access must belong to that region. -/
theorem mem_step {Data : Nat → Prop} {h : History T} {s : RAState T}
    {b : RA.State T} {e : XEvent T}
    (tracks : ∀ x, Data x → Tracks h s x) (data : ∀ x, Covers e x → Data x)
    (hs : RA.Step s.bytes e b) (ok : detects .conflict h (.mem e) = false) :
    SCStep (RA.finalMem s.bytes) e (RA.finalMem b) ∧
      ∀ x, Data x → Tracks (record h (.mem e)) { s with bytes := b } x :=
  Proofs.mem_step tracks data hs ok

/-- A synchronization edge preserves the invariant on each tracked byte. -/
theorem sync_step {h : History T} {s : RAState T} {x : Nat}
    (tracks : Tracks h s x) (t : T) (op : Sync T) :
    Tracks (record h (.sync t op)) (s.transfer (op.edge t).1 (op.edge t).2) x :=
  Proofs.sync_step tracks t op

/-- Explicit synchronization transmits the byte bounds along HB paths. -/
theorem ra_replay {as : List (Action T)} {s : RAState T}
    (run : Execution RAStep (RAState.embed (RA.initial m)) as s)
    (ok : clean .conflict [] as = true) :
    Execution step m as (RA.finalMem s.bytes) :=
  Proofs.sync_replay run ok

/-- Same control, protocol endpoints, action word and final byte memory. -/
theorem of_ra {P : Control.Program (extended T) T Q} {q q' : Q × World T}
    {as : List (Action T)} (run : RARuns P q q' m as u) :
    Runs .conflict P q q' m as u :=
  Proofs.sync_of_ra run

variable {P : Control.Program (extended T) T Q} {q q' : Q × World T}
    {as : List (Action T)}

/-- Use fresh timestamps in issue order and the latest bytes for every read.
The schedule rules out RMWs and supplies the same synchronization steps. -/
theorem of_sc (sched : Visible.Runs (schedule P) q as q') (sc : Execution step m as u) :
    RARuns P q q' m as u :=
  Proofs.sync_of_sc sched sc

/-- DRF–SC for explicit mutexes and one-shot threads. Only reachable SC
prefixes need to be free of unordered plain conflicts. -/
theorem ra_iff_sc_of_no_fault (h : ¬ Fault (schedule P) id .conflict step q m) :
    RARuns P q q' m as u ↔ Visible.Runs (schedule P) q as q' ∧ Execution step m as u := by
  refine ⟨fun run => ?_, fun ⟨hc, hm⟩ => of_sc hc hm⟩
  obtain ⟨hc, _, _, hm, rfl⟩ := (of_ra run).resolve_left h
  exact ⟨hc, hm⟩

/-- Starting from zero timestamps, one invariant supports arbitrarily many
successive ordinary SC turns in the *same* history. -/
theorem extendible (m : Mem) :
    ∃ I : RAState T → Prop, I (RAState.embed (RA.initial m)) ∧
      ∀ s, I s → ∀ a u, Protocol.step (RA.finalMem s.bytes) a u →
        (∀ t x xs ys, a ≠ .mem (.rmw t x xs ys)) →
        ∃ v, RAStep s a v ∧ RA.finalMem v.bytes = u ∧ I v :=
  Proofs.extendible m

end Protocol

end Silmaril.Machine.MemInterface.V2.Sail.RaceUB
