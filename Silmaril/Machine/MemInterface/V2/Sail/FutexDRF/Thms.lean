module

public import Silmaril.Machine.MemInterface.V2.Sail.FutexDRF.Defs
public import Silmaril.Machine.MemInterface.V2.Sail.ExtensionSimulation.Race.Thms
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.FutexDRF.Transport

/-! # DRF–SC for plain data protected by a three-state atomic word and futex -/

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.FutexDRF

open Silmaril.X86.MemoryModel.Tso
open AtomicWord.WithFutex (PC Extra Exclusive)
open ExtensionRace (run Runs Fault actions)
open ExtensionRace.WithFutex (profile sync Separated Checked)

variable {T Q : Type} {a : Futex.Addr} {pc : Q → PC}
    {P : Control.Program AtomicWord.WithFutex.interface T Q}

/-- The local check discharges both parts of the existing reservation obligation. -/
theorem separated (ok : Discipline a pc P) : Separated (· = a) P.interleave :=
  Proofs.separated ok

variable [DecidableEq T] {q q' : T → Q} {m u : Mem}
    {b : RaceLadder.Model} {p : RaceUB.Policy} {es : List (XEvent T ⊕ Extra T)}

/-- No reachable first fault, even if its tentative reply is infeasible
or the TSO buffers have not yet drained. -/
theorem no_fault (ok : Discipline a pc P) (start : Unheld pc q) :
    ¬ Fault (profile T b) sync p P.interleave q m :=
  Proofs.no_fault ok start

/-- Every actual prefix replays on SC with the same mixed word, control,
readiness of enabled issuers, and any observable final memory. -/
theorem replay (ok : Discipline a pc P) (start : Unheld pc q) {s}
    (path : Visible.Runs (run (profile T b) P.interleave) (q, (profile T b).initial m) es (q', s)) :
    ∃ v, Visible.Runs (run (profile T .sc) P.interleave) (q, (profile T .sc).initial m) es (q', v) ∧
      (∀ t, (profile T b).enabled t s → (profile T .sc).enabled t v) ∧
      (∀ u, (profile T b).final s u → (profile T .sc).final v u) :=
  Proofs.replay ok start path

/-- At most one thread holds the lock. It sees every preceding plain
event in the actual happens-before monitor. No completion is required. -/
theorem history (ok : Discipline a pc P) (start : Unheld pc q) {s}
    (path : Visible.Runs (run (profile T b) P.interleave) (q, (profile T b).initial m) es (q', s)) :
    Exclusive (pc ∘ q') ∧
    ∀ t, pc (q' t) = .held → ∀ mark ∈ (actions sync es).foldl RaceUB.record [], mark.seen (.thread t) = true :=
  Proofs.history ok start path

/-- Defined behaviors coincide, including the full finite word and final
partial byte memory. The TSO final test requires empty buffers. -/
theorem runs_iff (ok : Discipline a pc P) (start : Unheld pc q) :
    Runs (profile T b) P.interleave q q' m es u ↔ Runs (profile T .sc) P.interleave q q' m es u :=
  ExtensionSimulation.WithFutex.drf_iff (separated ok) (no_fault ok start)

/-- Both policies on all three machines agree exactly with defined SC. -/
theorem checked_iff (ok : Discipline a pc P) (start : Unheld pc q) :
    Checked b p P.interleave q q' m es u ↔ Runs (profile T .sc) P.interleave q q' m es u :=
  (ExtensionRace.checked_iff_of_no_fault (no_fault ok start)).trans (runs_iff ok start)

end Silmaril.Machine.MemInterface.V2.Sail.FutexDRF
