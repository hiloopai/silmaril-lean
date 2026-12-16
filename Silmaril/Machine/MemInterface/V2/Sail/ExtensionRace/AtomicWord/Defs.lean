module

public import Silmaril.Machine.MemInterface.V2.Sail.ExtensionRace.Memory.Defs
public import Silmaril.Machine.MemInterface.V2.Sail.ExtensionRace.Reservation.Defs
public import Silmaril.Machine.MemInterface.V2.Sail.AtomicWord.Defs

/-! # Race policies on ordinary data alongside reserved atomic words -/

@[expose] public section

namespace Silmaril.Machine.MemInterface.V2.Sail.ExtensionRace.AtomicWord

open Sail.AtomicWord CategoryTheory

/-- Atomic replies and word modifications are checked by the actual handlers. -/
def profile (T : Type) [DecidableEq T] : RaceLadder.Model → Profile api T (Event T)
  | .sc => ⟨scModel T, start .sc, finish .sc, fun _ _ => True, fun h => ⟨h.1, trivial⟩⟩
  | .tso => ⟨tsoModel T, start .tso, finish .tso, fun _ _ => True, fun h => ⟨h.1, trivial⟩⟩
  | .ra => ⟨raModel T, start .ra, finish .ra, fun _ _ => True, fun h => ⟨h.1, trivial⟩⟩

variable {T Q : Type}

/-- Channel numbers here are word base addresses. A failed CAS creates no
edge. Every successful RMW carries forward the prior release sequence. -/
def sync (e : Event T) : Option (T × RaceUB.Sync T) :=
  if e.cmd.releases then some (e.thread, .release e.cmd.addr.val)
  else if e.cmd.acquires e.old then some (e.thread, .acquire e.cmd.addr.val)
  else none

/-- Static client discipline, including the final plain offer before UB. -/
abbrev Separated (words : Sail.Futex.Addr → Prop) (P : Control.Program iface T Q) :=
  Reservation (A := api) words (fun c => words c.addr) P

variable [DecidableEq T]

/-- No auxiliary state survives forgetting this API. -/
def maps (b : RaceLadder.Model) : MemoryMaps (profile T b) b := by
  cases b <;> exact ⟨𝟙 _, 𝟙 _, fun _ => rfl, fun _ => rfl, fun _ _ => trivial,
    fun _ _ h => h, fun _ _ h => h⟩

/-- Use with a separation proof when claiming publication or race freedom. -/
abbrev Checked (b : RaceLadder.Model) (p : RaceUB.Policy) (P : Control.Program iface T Q) :=
  ExtensionRace.Checked (profile T b) sync p P

end Silmaril.Machine.MemInterface.V2.Sail.ExtensionRace.AtomicWord
