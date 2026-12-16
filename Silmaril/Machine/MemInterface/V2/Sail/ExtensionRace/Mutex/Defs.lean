module

public import Silmaril.Machine.MemInterface.V2.Sail.ExtensionRace.Memory.Defs
public import Silmaril.Machine.MemInterface.V2.Sail.Mutex.Defs

/-! # Race policies for the Sail mutex handlers -/

@[expose] public section

namespace Silmaril.Machine.MemInterface.V2.Sail.ExtensionRace.Mutex

open Sail.Mutex

/-- Untouched ownership and publication semantics. The gate is always open. -/
def profile (T : Type) [DecidableEq T] : RaceLadder.Model → Profile api T (Event T)
  | .sc => ⟨sc, scInitial, scFinal, enabled, fun h => ⟨h.1.1, trivial⟩⟩
  | .tso => ⟨tso, tsoInitial, tsoFinal, enabled, fun h => ⟨h.1.1, trivial⟩⟩
  | .ra => ⟨ra, raInitial, raFinal, enabled, fun h => ⟨h.1.1, trivial⟩⟩

variable {T : Type} [DecidableEq T]

/-- Initialize all locks free and their publication views to zero. -/
def maps (b : RaceLadder.Model) : MemoryMaps (profile T b) b :=
  match b with
  | .sc => ⟨Extension.frameLift (core .sc) (free ()), Extension.frameProj (core .sc) _,
      fun _ => rfl, fun _ => rfl, fun _ _ => trivial, fun _ _ h => h, fun _ _ h => h⟩
  | .tso => ⟨Extension.frameLift (core .tso) (free ()), Extension.frameProj (core .tso) _,
      fun _ => rfl, fun _ => rfl, fun _ _ => trivial, fun _ _ h => h, fun _ _ h => h⟩
  | .ra => ⟨Extension.frameLift (core .ra) (free (fun _ _ => 0)), Extension.frameProj (core .ra) _,
      fun _ => rfl, fun _ => rfl, fun _ _ => trivial, fun _ _ h => h, fun _ _ h => h⟩

/-- The full observation includes successful mutex calls. -/
abbrev Checked {Q : Type} (b : RaceLadder.Model) (p : RaceUB.Policy)
    (P : Control.Program Sail.Mutex.interface T Q) :=
  ExtensionRace.Checked (profile T b) sync p P

/-- Ownership is observable at an arbitrary prefix, including before drainage. -/
def owners (b : RaceLadder.Model) : (profile T b).model.base.State → Owners T :=
  match b with
  | .sc | .tso | .ra => fun s => s.2.owner

/-- Each byte of a plain offer has a protecting mutex, held by its issuer.
Every preceding plain access to that byte used the same mutex. -/
def ProtectedOffers {Q : Type} (b : RaceLadder.Model) (P : Control.Program Sail.Mutex.interface T Q)
    (q : Q) (m : Silmaril.X86.MemoryModel.Tso.Mem) : Prop :=
  ∀ ⦃pre a s t c r e d⦄, Visible.Runs (run (profile T b) P) (q, (profile T b).initial m) pre (a, s) →
    P.issue a t (.inl c) r d → Control.Observes t c r e →
    ∀ x, RaceUB.Covers e x → ∃ k, Protected k x none pre ∧ owners b s k = some e.thread

end Silmaril.Machine.MemInterface.V2.Sail.ExtensionRace.Mutex
