module

public import Silmaril.Machine.MemInterface.V2.Sail.ExtensionRace.Memory.Defs
public import Silmaril.Machine.MemInterface.V2.Sail.ExtensionRace.Reservation.Defs
public import Silmaril.Machine.MemInterface.V2.Sail.Futex.Models

/-! # Race policies for the gated Sail futex scheduler -/

@[expose] public section

namespace Silmaril.Machine.MemInterface.V2.Sail.ExtensionRace.Futex

open Sail.Futex V2.X86 Silmaril.X86.MemoryModel.Tso

/-- Pending and selected threads must resume before issuing a plain request. -/
def profile (T : Type) [DecidableEq T] : RaceLadder.Model → Profile Sail.Futex.interface T (Event T)
  | .sc => ⟨sc T, scInitial, scFinal, enabled, fun h => ⟨h.2.1.1, h.1⟩⟩
  | .tso => ⟨tso T, tsoInitial, tsoFinal, enabled, fun h => ⟨h.2.1.1, h.1⟩⟩
  | .ra => ⟨ra T, raInitial, raFinal, enabled, fun h => ⟨h.2.1.1, h.1⟩⟩

/-- Wait, wake and either kind of resume have no happens-before edge. -/
def sync {T : Type} : Edges T (Event T) := fun _ => none

/-- Both kinds of request name a reserved word. Resume uses the thread's slot. -/
def allowed (words : Addr → Prop) : Sail.Futex.Cmd → Prop
  | .wait a _ | .wake a _ => words a
  | .resume => True

abbrev Separated {T Q : Type} (words : Addr → Prop)
    (P : Control.Program (Extension.sum x86Interface Sail.Futex.interface) T Q) :=
  Reservation words (allowed words) P

variable {T Q : Type} [DecidableEq T]

/-- The embeddings initialize every slot to idle. -/
def maps (b : RaceLadder.Model) : MemoryMaps (profile T b) b :=
  match b with
  | .sc => ⟨embed (core .sc) id, project (core .sc) id,
      fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ h => h, fun _ _ h => h⟩
  | .tso => ⟨embed (core .tso) XState.memory, project (core .tso) XState.memory,
      fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ h => h, fun _ _ h => h⟩
  | .ra => ⟨embed (core .ra) RA.finalMem, project (core .ra) RA.finalMem,
      fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ h => h, fun _ _ h => h⟩

abbrev Checked (b : RaceLadder.Model) (p : RaceUB.Policy)
    (P : Control.Program (Extension.sum x86Interface Sail.Futex.interface) T Q) :=
  ExtensionRace.Checked (profile T b) sync p P

end Silmaril.Machine.MemInterface.V2.Sail.ExtensionRace.Futex
