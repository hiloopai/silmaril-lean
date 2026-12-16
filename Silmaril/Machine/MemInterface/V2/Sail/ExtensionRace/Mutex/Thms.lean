module

public import Silmaril.Machine.MemInterface.V2.Sail.ExtensionRace.Mutex.Defs
public import Silmaril.Machine.MemInterface.V2.Sail.ExtensionRace.Memory.Thms
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.ExtensionRace.Mutex

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.ExtensionRace.Mutex

open Sail.Mutex V2.X86 Silmaril.X86.MemoryModel.Tso

variable {T Q : Type} [DecidableEq T] {b : RaceLadder.Model} {p : RaceUB.Policy}
    {P : Control.Program Sail.Mutex.interface T Q}
    {q q' : Q} {m u : Mem} {es : List (WordEvent T)}

theorem run_eq :
    run (profile T b) P = P.run (profile T b).model.handle (profile T b).model.base.env := by
  apply ExtensionRace.run_eq
  cases b <;> exact fun _ _ => trivial

theorem memory_iff {C : Control.Program x86Interface T Q} {xs : List (XEvent T)} :
    Checked b p (C.map (Extension.inl x86Interface api)) q q' m (xs.map Sum.inl) u ↔
      RaceLadder.Checked b p C q q' m xs u :=
  memory_checked (maps b)

/-- Retain owners and use the mutexes' actual publication views on each HB edge. -/
theorem ra_conflict_replay :
    Replay (profile T .ra) (profile T .sc) sync .conflict P q m :=
  Proofs.ra_conflict_replay

theorem ra_to_conflict (h : Checked .ra p P q q' m es u) :
    Checked .sc .conflict P q q' m es u :=
  checked_to_conflict ra_conflict_replay h

/-- A byte-wise locking discipline excludes even pre-reply faults. -/
theorem no_fault (guard : ProtectedOffers b P q m) : ¬ Fault (profile T b) sync p P q m :=
  Proofs.no_fault guard

theorem checked_iff_of_protected (guard : ProtectedOffers b P q m) :
    Checked b p P q q' m es u ↔ Runs (profile T b) P q q' m es u :=
  checked_iff_of_no_fault (no_fault guard)

end Silmaril.Machine.MemInterface.V2.Sail.ExtensionRace.Mutex
