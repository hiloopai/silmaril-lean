module

public import Silmaril.Machine.MemInterface.V2.Sail.ExtensionRace.AtomicWord.Defs
public import Silmaril.Machine.MemInterface.V2.Sail.ExtensionRace.Memory.Thms
public import Silmaril.Machine.MemInterface.V2.Sail.ExtensionRace.Reservation.Thms
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.ExtensionRace.AtomicWord

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.ExtensionRace.AtomicWord

open Sail.AtomicWord V2.X86 Silmaril.X86.MemoryModel.Tso

variable {T Q : Type} [DecidableEq T] {b : RaceLadder.Model} {p : RaceUB.Policy}
    {P : Control.Program iface T Q} {words : Sail.Futex.Addr → Prop}
    {q q' : Q} {m u : Mem} {es : List (XEvent T ⊕ Event T)}

theorem run_eq :
    run (profile T b) P = P.run (profile T b).model.handle (profile T b).model.base.env := by
  apply ExtensionRace.run_eq
  cases b <;> exact fun _ _ => trivial

theorem memory_iff {C : Control.Program x86Interface T Q} {xs : List (XEvent T)} :
    Checked b p (C.map (Extension.inl x86Interface api)) q q' m (xs.map Sum.inl) u ↔
      RaceLadder.Checked b p C q q' m xs u :=
  memory_checked (maps b)

/-- A conservative checker may omit edges, including all of them. It may
never invent an edge or skip execution of the atomic operation. -/
theorem replay_with_edges {edges : Edges T (Event T)} (sep : Separated words P)
    (sound : ∀ e, edges e = none ∨ edges e = sync e) :
    Replay (profile T .ra) (profile T .sc) edges .conflict P q m :=
  Proofs.ra_conflict_replay sep sound

/-- Successful release/acquire operations transfer the carried views.
Plain data may never alias a reserved word. -/
theorem ra_conflict_replay (sep : Separated words P) :
    Replay (profile T .ra) (profile T .sc) sync .conflict P q m :=
  replay_with_edges sep (fun _ => .inr rfl)

theorem ra_to_conflict (sep : Separated words P) (h : Checked .ra p P q q' m es u) :
    Checked .sc .conflict P q q' m es u :=
  checked_to_conflict (ra_conflict_replay sep) h

end Silmaril.Machine.MemInterface.V2.Sail.ExtensionRace.AtomicWord
