module

public import Silmaril.Machine.MemInterface.V2.Sail.ExtensionRace.Mutex.Thms
public import Silmaril.Machine.MemInterface.V2.Sail.ExtensionRace.Futex.Thms
public import Silmaril.Machine.MemInterface.V2.Sail.ExtensionRace.AtomicWord.Thms
public import Silmaril.Machine.MemInterface.V2.Sail.ExtensionRace.WithFutex.Thms
public import Silmaril.Machine.MemInterface.V2.Sail.ExtensionSimulation.Mutex.Thms
public import Silmaril.Machine.MemInterface.V2.Sail.ExtensionSimulation.Futex.Thms
public import Silmaril.Machine.MemInterface.V2.Sail.ExtensionSimulation.AtomicWord.Thms
public import Silmaril.Machine.MemInterface.V2.Sail.ExtensionSimulation.WithFutex.Thms
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.ExtensionSimulation.Reservation
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.ExtensionSimulation.Race

/-!
# Concrete race-policy inclusions for the extended Sail handlers

SC embeds without any separation hypothesis. The TSO → RA hypotheses
exclude buffered comparisons and partially overwritten atomic words.
See the [API guide](../README.md).
-/

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.ExtensionSimulation

open Silmaril.X86.MemoryModel.Tso
open ExtensionRace (Fault Runs Replay checked_mono replay_of_hom)

variable {T Q : Type} {words : Sail.Futex.Addr → Prop}
    {q q' : Q} {m u : Mem} {p : RaceUB.Policy} {b : RaceLadder.Model}

namespace Mutex

open ExtensionRace.Mutex
open Sail.Mutex (sync)

variable {P : Control.Program Sail.Mutex.interface T Q}
    {es : List (Sail.Mutex.WordEvent T)}

variable [DecidableEq T]

theorem sc_tso_replay : Replay (profile T .sc) (profile T .tso) sync p P q m :=
  replay_of_hom (M := profile T .sc) (N := profile T .tso) Sail.Mutex.scToTso
    rfl (fun _ _ ready => ready) (fun _ _ eq => congrArg (xembed (Tid := T)) eq)

theorem tso_ra_replay :
    Replay (profile T .tso) (profile T .ra) sync p P q m :=
  ExtensionSimulation.Proofs.mutex_replay

theorem ww_ladder :
    let ww := fun b => Checked b .writesOnly P q q' m es u
    (ww .sc → ww .tso) ∧ (ww .tso → ww .ra) ∧ (ww .ra → Checked .sc .conflict P q q' m es u) :=
  ExtensionRace.ww_ladder (profile T) sc_tso_replay tso_ra_replay ra_conflict_replay

theorem conflict_iff :
    Checked b .conflict P q q' m es u ↔ Checked .sc .conflict P q q' m es u :=
  ExtensionSimulation.Proofs.conflict_iff (profile T) sc_tso_replay tso_ra_replay ra_conflict_replay

/-- SC conflict freedom gives equality of the *defined* finite observations. -/
theorem drf_iff (safe : ¬ Fault (profile T .sc) sync .conflict P q m) :
    Runs (profile T b) P q q' m es u ↔ Runs (profile T .sc) P q q' m es u :=
  ExtensionSimulation.Proofs.drf_iff (profile T) sc_tso_replay tso_ra_replay ra_conflict_replay safe

/-- It is enough to check the byte-wise locking discipline on SC prefixes alone. -/
theorem protected_iff (guard : ProtectedOffers .sc P q m) :
    Runs (profile T b) P q q' m es u ↔ Runs (profile T .sc) P q q' m es u :=
  drf_iff (no_fault guard)

end Mutex

namespace Futex

open ExtensionRace.Futex

variable {P : Control.Program (Extension.sum V2.X86.x86Interface Sail.Futex.interface) T Q}
    {es : List (XEvent T ⊕ Sail.Futex.Event T)}

/-- The mixed race discipline implies the weaker comparison guard. -/
theorem separated_reserved (sep : Separated words P) : Reserved words P :=
  ExtensionSimulation.Proofs.separated_reserved sep

variable [DecidableEq T]

theorem sc_tso_replay : Replay (profile T .sc) (profile T .tso) sync p P q m :=
  replay_of_hom (M := profile T .sc) (N := profile T .tso) (Sail.Futex.scToTso T)
    rfl (fun _ _ ready => ready) (fun _ _ eq => congrArg (xembed (Tid := T)) eq)

theorem tso_ra_replay (sep : Reserved words P) :
    Replay (profile T .tso) (profile T .ra) sync p P q m :=
  ExtensionSimulation.Proofs.wait_replay sep

/-- Comparisons in the SC embedding have no pending overlap. -/
theorem sc_ra_replay : Replay (profile T .sc) (profile T .ra) sync p P q m :=
  ExtensionSimulation.Proofs.sc_wait_replay

/-- Even without reservation, conflict UB agrees between SC and RA. -/
theorem ra_conflict_iff :
    Checked .ra .conflict P q q' m es u ↔ Checked .sc .conflict P q q' m es u :=
  ⟨checked_mono ra_conflict_replay, checked_mono sc_ra_replay⟩

theorem ww_ladder (sep : Reserved words P) :
    let ww := fun b => Checked b .writesOnly P q q' m es u
    (ww .sc → ww .tso) ∧ (ww .tso → ww .ra) ∧ (ww .ra → Checked .sc .conflict P q q' m es u) :=
  ExtensionRace.ww_ladder (profile T) sc_tso_replay (tso_ra_replay sep) ra_conflict_replay

theorem conflict_iff (sep : Reserved words P) :
    Checked b .conflict P q q' m es u ↔ Checked .sc .conflict P q q' m es u :=
  ExtensionSimulation.Proofs.conflict_iff (profile T) sc_tso_replay (tso_ra_replay sep) ra_conflict_replay

/-- SC conflict freedom gives equality of the *defined* finite observations. -/
theorem drf_iff (sep : Reserved words P) (safe : ¬ Fault (profile T .sc) sync .conflict P q m) :
    Runs (profile T b) P q q' m es u ↔ Runs (profile T .sc) P q q' m es u :=
  ExtensionSimulation.Proofs.drf_iff (profile T) sc_tso_replay (tso_ra_replay sep) ra_conflict_replay safe

end Futex

namespace AtomicWord

open ExtensionRace.AtomicWord

variable {P : Control.Program Sail.AtomicWord.iface T Q}
    {es : List (XEvent T ⊕ Sail.AtomicWord.Event T)}

variable [DecidableEq T]

theorem separated_events (sep : Separated words P) {x y}
    (h : Visible.Runs (ExtensionRace.run (profile T .tso) P) x es y) :
    ∀ e ∈ es, Allowed words e :=
  ExtensionSimulation.Proofs.atomic_events sep h

theorem sc_tso_replay : Replay (profile T .sc) (profile T .tso) sync p P q m :=
  replay_of_hom (M := profile T .sc) (N := profile T .tso) Sail.AtomicWord.scToTso
    rfl (fun _ _ ready => ready) (fun _ _ eq => congrArg (xembed (Tid := T)) eq)

theorem tso_ra_replay (sep : Separated words P) :
    Replay (profile T .tso) (profile T .ra) sync p P q m :=
  ExtensionSimulation.Proofs.atomic_replay sep

theorem ww_ladder (sep : Separated words P) :
    let ww := fun b => Checked b .writesOnly P q q' m es u
    (ww .sc → ww .tso) ∧ (ww .tso → ww .ra) ∧ (ww .ra → Checked .sc .conflict P q q' m es u) :=
  ExtensionRace.ww_ladder (profile T) sc_tso_replay (tso_ra_replay sep) (ra_conflict_replay sep)

theorem conflict_iff (sep : Separated words P) :
    Checked b .conflict P q q' m es u ↔ Checked .sc .conflict P q q' m es u :=
  ExtensionSimulation.Proofs.conflict_iff (profile T) sc_tso_replay (tso_ra_replay sep) (ra_conflict_replay sep)

/-- SC conflict freedom gives equality of the *defined* finite observations. -/
theorem drf_iff (sep : Separated words P) (safe : ¬ Fault (profile T .sc) sync .conflict P q m) :
    Runs (profile T b) P q q' m es u ↔ Runs (profile T .sc) P q q' m es u :=
  ExtensionSimulation.Proofs.drf_iff (profile T) sc_tso_replay (tso_ra_replay sep) (ra_conflict_replay sep) safe

end AtomicWord

namespace WithFutex

open ExtensionRace.WithFutex

variable {P : Control.Program Sail.AtomicWord.WithFutex.interface T Q}
    {es : List (XEvent T ⊕ Sail.AtomicWord.WithFutex.Extra T)}

variable [DecidableEq T]

theorem separated_events (sep : Separated words P) {x y}
    (h : Visible.Runs (ExtensionRace.run (profile T .tso) P) x es y) :
    ∀ e ∈ es, Allowed words e :=
  ExtensionSimulation.Proofs.joint_events sep h

theorem sc_tso_replay : Replay (profile T .sc) (profile T .tso) sync p P q m :=
  replay_of_hom (M := profile T .sc) (N := profile T .tso) Sail.AtomicWord.WithFutex.scToTso
    rfl (fun _ _ ready => ready) (fun _ _ eq => congrArg (xembed (Tid := T)) eq)

theorem tso_ra_replay (sep : Separated words P) :
    Replay (profile T .tso) (profile T .ra) sync p P q m :=
  ExtensionSimulation.Proofs.joint_replay sep

theorem ww_ladder (sep : Separated words P) :
    let ww := fun b => Checked b .writesOnly P q q' m es u
    (ww .sc → ww .tso) ∧ (ww .tso → ww .ra) ∧ (ww .ra → Checked .sc .conflict P q q' m es u) :=
  ExtensionRace.ww_ladder (profile T) sc_tso_replay (tso_ra_replay sep) (ra_conflict_replay sep)

theorem conflict_iff (sep : Separated words P) :
    Checked b .conflict P q q' m es u ↔ Checked .sc .conflict P q q' m es u :=
  ExtensionSimulation.Proofs.conflict_iff (profile T) sc_tso_replay (tso_ra_replay sep) (ra_conflict_replay sep)

/-- SC conflict freedom gives equality of the *defined* finite observations. -/
theorem drf_iff (sep : Separated words P) (safe : ¬ Fault (profile T .sc) sync .conflict P q m) :
    Runs (profile T b) P q q' m es u ↔ Runs (profile T .sc) P q q' m es u :=
  ExtensionSimulation.Proofs.drf_iff (profile T) sc_tso_replay (tso_ra_replay sep) (ra_conflict_replay sep) safe

open Sail.AtomicWord.WithFutex (fragment PC)

omit [DecidableEq T] in
theorem fragment_separated (a : Sail.Futex.Addr) :
    Separated (· = a) (fragment (T := T) a).interleave :=
  ExtensionSimulation.Proofs.fragment_separated a

/-- The lock fragment has no plain offers, even on a blocked or retrying path. -/
theorem fragment_safe (a : Sail.Futex.Addr) (pc : T → PC) :
    ¬ Fault (profile T b) sync p (fragment a).interleave pc m :=
  ExtensionSimulation.Proofs.fragment_safe a b pc

/-- For every schedule of the word-only lock fragment, both race policies
on all three machines give exactly the defined SC observations. -/
theorem fragment_iff (a : Sail.Futex.Addr) (pc pc' : T → PC) :
    Checked b p (fragment a).interleave pc pc' m es u ↔
      Runs (profile T .sc) (fragment a).interleave pc pc' m es u :=
  (ExtensionRace.checked_iff_of_no_fault (fragment_safe a pc)).trans
    (drf_iff (fragment_separated a) (fragment_safe a pc))

end WithFutex

end Silmaril.Machine.MemInterface.V2.Sail.ExtensionSimulation
