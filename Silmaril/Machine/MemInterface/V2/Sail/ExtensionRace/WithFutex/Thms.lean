module

public import Silmaril.Machine.MemInterface.V2.Sail.ExtensionRace.WithFutex.Defs
public import Silmaril.Machine.MemInterface.V2.Sail.ExtensionRace.Memory.Thms
public import Silmaril.Machine.MemInterface.V2.Sail.ExtensionRace.Reservation.Thms
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.ExtensionRace.WithFutex

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.ExtensionRace.WithFutex

open Sail.AtomicWord.WithFutex V2.X86 Silmaril.X86.MemoryModel.Tso

variable {T Q : Type} [DecidableEq T] {b : RaceLadder.Model} {p : RaceUB.Policy}
    {P : Control.Program Sail.AtomicWord.WithFutex.interface T Q} {words : Sail.Futex.Addr → Prop}
    {q q' : Q} {m u : Mem} {es : List (XEvent T ⊕ Extra T)}

theorem run_sc :
    ExtensionRace.run (profile T .sc) P =
      Sail.AtomicWord.WithFutex.run (Sail.AtomicWord.scModel T) id P := by
  unfold ExtensionRace.run Sail.AtomicWord.WithFutex.run
  congr 1; funext x z y; cases z <;> rfl

theorem run_tso :
    ExtensionRace.run (profile T .tso) P =
      Sail.AtomicWord.WithFutex.run (Sail.AtomicWord.tsoModel T) XState.memory P := by
  unfold ExtensionRace.run Sail.AtomicWord.WithFutex.run
  congr 1; funext x z y; cases z <;> rfl

theorem run_ra :
    ExtensionRace.run (profile T .ra) P =
      Sail.AtomicWord.WithFutex.run (Sail.AtomicWord.raModel T) RA.finalMem P := by
  unfold ExtensionRace.run Sail.AtomicWord.WithFutex.run
  congr 1; funext x z y; cases z <;> rfl

theorem memory_iff {C : Control.Program x86Interface T Q} {xs : List (XEvent T)} :
    Checked b p (C.map (Extension.inl x86Interface ops)) q q' m (xs.map Sum.inl) u ↔
      RaceLadder.Checked b p C q q' m xs u :=
  memory_checked (maps b)

/-- Preserve slots and word bytes on every clean prefix. Only the atomic
operations transmit HB, and the wait sees the same shared snapshot. -/
theorem ra_conflict_replay (sep : Separated words P) :
    Replay (profile T .ra) (profile T .sc) sync .conflict P q m :=
  Proofs.ra_conflict_replay sep

theorem ra_to_conflict (sep : Separated words P) (h : Checked .ra p P q q' m es u) :
    Checked .sc .conflict P q q' m es u :=
  checked_to_conflict (ra_conflict_replay sep) h

end Silmaril.Machine.MemInterface.V2.Sail.ExtensionRace.WithFutex
