module

public import Silmaril.Machine.MemInterface.V2.Sail.SQLiteMutex.Defs
public import Silmaril.Machine.MemInterface.V2.Sail.ExtensionRace.Defs

/-! # Scheduling mutex calls alongside memory or another typed interface -/

@[expose] public section

namespace Silmaril.Machine.MemInterface.V2.Sail.SQLiteMutex

open CategoryTheory Silmaril.X86.MemoryModel.Tso V2.X86

variable {I : Interface.{0, 0}} {T E S V Q : Type}

structure Event (T : Type) where
  thread : T
  cmd : Op
  reply : cmd.Reply
  edge : Option Mutex.Op

def Event.sync (e : Event T) : Option (T × RaceUB.Sync T) :=
  e.edge.map fun op => (e.thread, op.sync)

abbrev Joint (S T V : Type) := S × State T × V

/-- Drop lifetime and recursion information but keep publication and ownership. -/
def project (s : Joint S T V) : S × Mutex.Locks T V :=
  (s.1, ⟨s.2.1.owners, s.2.2⟩)

def publish (vis : Mutex.Visibility T S V) (t : T) (edge : Option Mutex.Op)
    (s u : Joint S T V) : Prop :=
  match edge with
  | none => u.1 = s.1 ∧ u.2.2 = s.2.2
  | some op => vis t op s.1 s.2.2 u.1 u.2.2

/-- Only defined completions advance control. Allocation availability is a
per-call choice. Publication guards and the slot change are atomic. -/
def extra [DecidableEq T] (mode : Mode) (vis : Mutex.Visibility T S V) :
    Control.Handler api T (Event T) (Joint S T V) :=
  fun t c r e s u => ∃ available d, step mode available s.2.1 t c = .done r d ∧
    e = ⟨t, c, r, d.edge⟩ ∧ u.2.1 = d.apply ∧ publish vis t d.edge s u

abbrev interface := Extension.sum x86Interface api

abbrev Model (I : Interface.{0, 0}) (T E : Type) :=
  Extension.Extended I api T E (Event T)

def forget (I : Interface.{0, 0}) (T E : Type) := Extension.forget I api T E (Event T)
def forgetStep (I : Interface.{0, 0}) := Extension.forgetStep I api
def forgetImpl (I : Interface.{0, 0}) := Extension.forgetImpl I api

/-- Ghost representation. Base steps keep slots and publication fixed. -/
abbrev extend [DecidableEq T] (mode : Mode) (M : Extension.Model I T E)
    (vis : Mutex.Visibility T M.State V) : Model I T E where
  base := Extension.frame M (State T × V)
  extra := extra mode vis

abbrev sc [DecidableEq T] (mode : Mode) :=
  extend (T := T) mode ⟨Mem, Control.sc, Control.noEnv⟩ Mutex.scSync
abbrev tso [DecidableEq T] (mode : Mode) :=
  extend (T := T) mode ⟨XState T, Control.tso, XFlush⟩ Mutex.tsoSync
abbrev ra [DecidableEq T] (mode : Mode) :=
  extend (T := T) mode ⟨RA.State T, RA.handler, RA.noEnv⟩ Mutex.raSync

/-- The empty-FIFO embedding preserves the exact SQLite event, including
whether the call transmits an ownership edge. -/
def scToTso [DecidableEq T] (mode : Mode) : sc (T := T) mode ⟶ tso mode where
  base := {
    fn := fun s => (xembed s.1, s.2)
    handles := fun h => ⟨⟨h.1.1, Bridge.sc_to_tso_handler _ _ _ _ _ h.1.2⟩, h.2⟩
    steps := fun h => h.1.elim }
  extra := by
    rintro t c r e s u ⟨a, d, h, he, hu, hv⟩
    refine ⟨a, d, h, he, hu, ?_⟩
    cases h : d.edge <;> simp_all [publish, Mutex.scSync, Mutex.tsoSync, xembed]

/-- A guarded alternative. Test the *request* so UB need not wait for a
successful reply. A placement may depend on the live set of ghost keys. -/
abbrev Forbidden (I : Interface.{0, 0}) (T : Type) := State T → I.Cmd → Prop

def overlaps (reserved : State T → Nat → Prop) : Forbidden x86Interface T
  | s, .read n _ req | s, .write n _ req _ _ =>
      ∃ x, RA.InSpan req.address.toNat n x ∧ reserved s x
  | _, .barrier _ => False

abbrev guarded [DecidableEq T] (mode : Mode) (M : Extension.Model I T E)
    (vis : Mutex.Visibility T M.State V) (bad : Forbidden I T) : Model I T E where
  base := { (extend mode M vis).base with
    handle := fun t c r e s u => ¬ bad s.2.1 c ∧ (extend mode M vis).base.handle t c r e s u }
  extra := extra mode vis

/-- Identity on joint states. Only defined steps are simulated. -/
def dropGuard [DecidableEq T] (mode : Mode) (M : Extension.Model I T E)
    (vis : Mutex.Visibility T M.State V) (bad : Forbidden I T) :
    guarded mode M vis bad ⟶ extend mode M vis :=
  ⟨⟨id, fun h => h.2, fun h => h⟩, fun h => h⟩

/-- First misuse after a feasible prefix. The reply in an offer witnesses
control readiness only. Diagnostics and blocking are not UB. -/
def misuse [DecidableEq T] (mode : Mode) (bad : Forbidden I T)
    (P : Control.Program (Extension.sum I api) T Q) (q : Q) (s : State T) : Prop :=
  (∃ t c r q', P.issue q t (.inl c) r q' ∧ bad s c) ∨
  (∃ t c r q' a f, P.issue q t (.inr c) r q' ∧ step mode a s t c = .ub f)

/-- First-fault may-UB semantics including the existing Sail data-race
policy. Supply the initial and final memory observations independently. -/
def checked [DecidableEq T] (mode : Mode) (M : Extension.Model x86Interface T (XEvent T))
    (vis : Mutex.Visibility T M.State V) (bad : Forbidden x86Interface T)
    (policy : RaceUB.Policy) (P : Control.Program interface T Q)
    (a : Q × Joint M.State T V) (es : List (XEvent T ⊕ Event T)) (b : Q × Joint M.State T V) : Prop :=
  let X := guarded mode M vis bad
  let runs := Visible.Runs (P.run X.handle X.base.env)
  let actions := ExtensionRace.actions (Event.sync (T := T))
  (∃ pre q s, runs a pre (q, s) ∧ RaceUB.clean policy [] (actions pre) = true ∧
    (misuse mode bad P q s.2.1 ∨ ∃ t c r e q', P.issue q t (.inl c) r q' ∧
      Control.Observes t c r e ∧
      RaceUB.detects policy ((actions pre).foldl RaceUB.record []) (.mem e) = true)) ∨
  (runs a es b ∧ RaceUB.clean policy [] (actions es) = true)

/-- Abstract control guesses a locally possible SQLite completion. The
target Sail mutex handler still validates every ownership change. -/
def boundary [DecidableEq T] (mode : Mode) (P : Control.Program interface T Q)
    (q : Q) (t : T) (edge : Option Mutex.Op) (q' : Q) : Prop :=
  ∃ c r a s d, P.issue q t (.inr c) r q' ∧ step mode a s t c = .done r d ∧ d.edge = edge

def abstractProgram [DecidableEq T] (mode : Mode) (P : Control.Program interface T Q) :
    Control.Program Mutex.interface T Q where
  silent q t q' := P.silent q t q' ∨ boundary mode P q t none q'
  issue
    | q, t, .inl c, r, q' => P.issue q t (.inl c) r q'
    | q, t, .inr op, _, q' => boundary mode P q t (some op) q'

def observe : XEvent T ⊕ Event T → Option (Mutex.WordEvent T)
  | .inl e => some (.inl e)
  | .inr e => e.edge.map fun op => .inr (e.thread, op)

end Silmaril.Machine.MemInterface.V2.Sail.SQLiteMutex
