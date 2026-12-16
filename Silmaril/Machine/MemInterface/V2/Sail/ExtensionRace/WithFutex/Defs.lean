module

public import Silmaril.Machine.MemInterface.V2.Sail.ExtensionRace.AtomicWord.Defs
public import Silmaril.Machine.MemInterface.V2.Sail.ExtensionRace.Futex.Defs
public import Silmaril.Machine.MemInterface.V2.Sail.AtomicWord.WithFutex.Defs

/-! # Atomic updates and blocking waits on the same reserved word -/

@[expose] public section

namespace Silmaril.Machine.MemInterface.V2.Sail.ExtensionRace.WithFutex

open Sail.AtomicWord.WithFutex Silmaril.X86.MemoryModel.Tso

/-- Exactly the joint handlers, with the same slot gate on private ticks and offers. -/
def profile (T : Type) [DecidableEq T] : RaceLadder.Model → Profile ops T (Extra T)
  | .sc => ⟨scModel T, Sail.Futex.scInitial, Sail.Futex.scFinal, Sail.Futex.enabled,
      fun h => ⟨h.2.1.1, h.1⟩⟩
  | .tso => ⟨tsoModel T, Sail.Futex.tsoInitial, Sail.Futex.tsoFinal, Sail.Futex.enabled,
      fun h => ⟨h.2.1.1, h.1⟩⟩
  | .ra => ⟨raModel T, Sail.Futex.raInitial, Sail.Futex.raFinal, Sail.Futex.enabled,
      fun h => ⟨h.2.1.1, h.1⟩⟩

variable {T Q : Type}

/-- Only a successful ordered word update can transmit a release. -/
def sync : Edges T (Extra T) := Sum.elim AtomicWord.sync Futex.sync

abbrev Separated (words : Sail.Futex.Addr → Prop)
    (P : Control.Program Sail.AtomicWord.WithFutex.interface T Q) :=
  Reservation (A := ops) words (Sum.elim (fun (c : Sail.AtomicWord.Cmd) => words c.addr) (Futex.allowed words)) P

variable [DecidableEq T]

/-- The two APIs together have the same forgotten model as futexes alone. -/
def maps (b : RaceLadder.Model) : MemoryMaps (profile T b) b := by
  let w := Futex.maps (T := T) b
  cases b <;> exact ⟨w.lift, w.proj,
    fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ h => h, fun _ _ h => h⟩

abbrev Checked (b : RaceLadder.Model) (p : RaceUB.Policy)
    (P : Control.Program Sail.AtomicWord.WithFutex.interface T Q) :=
  ExtensionRace.Checked (profile T b) sync p P

end Silmaril.Machine.MemInterface.V2.Sail.ExtensionRace.WithFutex
