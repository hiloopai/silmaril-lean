module

public import Silmaril.Proofs.Machine.MemInterface.V2.Sail.FutexDRF.History

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.FutexDRF.Proofs

open Silmaril.X86.MemoryModel.Tso
open AtomicWord.WithFutex (PC Extra Exclusive)
open ExtensionRace (run Runs Fault Replay actions)
open ExtensionRace.WithFutex (profile sync Checked)
open ExtensionSimulation.WithFutex (tso_ra_replay)

variable {T Q : Type} [DecidableEq T] {a : Futex.Addr} {pc : Q → PC}
    {P : Control.Program AtomicWord.WithFutex.interface T Q} {q q' : T → Q} {m u : Mem}
    {b : RaceLadder.Model} {p : RaceUB.Policy} {es : List (XEvent T ⊕ Extra T)}

private theorem back (ok : Discipline a pc P) :
    Replay (profile T b) (profile T .sc) sync .conflict P.interleave q m := by
  have ra := ExtensionRace.WithFutex.ra_conflict_replay (q := q) (m := m) (separated ok)
  cases b with
  | sc => exact fun _ _ _ path _ => ⟨_, path, fun _ => id, fun _ => id⟩
  | tso => exact (tso_ra_replay (separated ok)).trans ra
  | ra => exact ra

theorem no_fault (ok : Discipline a pc P) (start : Unheld pc q) :
    ¬ Fault (profile T b) sync p P.interleave q m := by
  intro bad
  apply sc_no_fault (m := m) ok start
  apply ExtensionRace.fault_mono (back (b := b) ok)
  cases p with
  | conflict => exact bad
  | writesOnly => exact ExtensionRace.fault_writesOnly_to_conflict bad

theorem replay (ok : Discipline a pc P) (start : Unheld pc q) {s}
    (path : Visible.Runs (run (profile T b) P.interleave) (q, (profile T b).initial m) es (q', s)) :
    ∃ v, Visible.Runs (run (profile T .sc) P.interleave) (q, (profile T .sc).initial m) es (q', v) ∧
      (∀ t, (profile T b).enabled t s → (profile T .sc).enabled t v) ∧
      (∀ u, (profile T b).final s u → (profile T .sc).final v u) :=
  back ok path ((ExtensionRace.clean_or_fault path).resolve_right (no_fault ok start))

theorem history (ok : Discipline a pc P) (start : Unheld pc q) {s}
    (path : Visible.Runs (run (profile T b) P.interleave) (q, (profile T b).initial m) es (q', s)) :
    Exclusive (pc ∘ q') ∧
    ∀ t, pc (q' t) = .held → ∀ mark ∈ (actions sync es).foldl RaceUB.record [], mark.seen (.thread t) = true := by
  obtain ⟨_, h, _⟩ := replay ok start path
  exact sc_history ok start h

end Silmaril.Machine.MemInterface.V2.Sail.FutexDRF.Proofs
