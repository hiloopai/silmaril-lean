module

public import Silmaril.Machine.MemInterface.V2.Sail.ExtensionRace.Futex.Defs
public import Silmaril.Machine.MemInterface.V2.Sail.ExtensionRace.Memory.Thms
public import Silmaril.Machine.MemInterface.V2.Sail.ExtensionRace.Reservation.Thms
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.ExtensionRace.Futex

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.ExtensionRace.Futex

open Sail.Futex V2.X86 Silmaril.X86.MemoryModel.Tso

variable {T Q : Type} [DecidableEq T] {b : RaceLadder.Model} {p : RaceUB.Policy}
    {P : Control.Program (Extension.sum x86Interface Sail.Futex.interface) T Q}
    {q q' : Q} {m u : Mem} {es : List (XEvent T ⊕ Event T)}

/-- All three schedulers are the futex owner's gated scheduler, including private ticks. -/
theorem run_sc :
    ExtensionRace.run (profile T .sc) P = Sail.Futex.run (scModel T) id P := by
  unfold ExtensionRace.run Sail.Futex.run
  congr 1; funext x z y; cases z <;> rfl

theorem run_tso :
    ExtensionRace.run (profile T .tso) P = Sail.Futex.run (tsoModel T) XState.memory P := by
  unfold ExtensionRace.run Sail.Futex.run
  congr 1; funext x z y; cases z <;> rfl

theorem run_ra :
    ExtensionRace.run (profile T .ra) P = Sail.Futex.run (raModel T) RA.finalMem P := by
  unfold ExtensionRace.run Sail.Futex.run
  congr 1; funext x z y; cases z <;> rfl

theorem memory_iff {C : Control.Program x86Interface T Q} {xs : List (XEvent T)} :
    Checked b p (C.map (Extension.inl x86Interface Sail.Futex.interface))
      q q' m (xs.map Sum.inl) u ↔ RaceLadder.Checked b p C q q' m xs u :=
  memory_checked (maps b)

/-- Replay all clean plain effects with the same heap at each comparison.
The same slot updates and wake choices remain possible. -/
theorem ra_conflict_replay :
    Replay (profile T .ra) (profile T .sc) sync .conflict P q m :=
  Proofs.ra_conflict_replay

theorem ra_to_conflict (h : Checked .ra p P q q' m es u) :
    Checked .sc .conflict P q q' m es u :=
  checked_to_conflict ra_conflict_replay h

/-- Hide parking and wake in a control graph that guesses their replies.
The projection can introduce new schedules and faults. -/
theorem erase_checked (h : Checked b p P q q' m es u) :
    RaceLadder.Checked b p (Extension.hide P) q q' m (Extension.expand (fun _ => []) es) u := by
  apply ExtensionRace.erase_checked (maps b) _ h
  cases b <;> intro t c r f s v hh <;> change Relation.ReflTransGen _ s.1 v.1 <;>
    rw [hh.2.2] <;> exact .refl

end Silmaril.Machine.MemInterface.V2.Sail.ExtensionRace.Futex
