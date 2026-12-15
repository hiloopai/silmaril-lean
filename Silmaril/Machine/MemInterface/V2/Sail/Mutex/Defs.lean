module

public import Silmaril.Machine.MemInterface.V2.Sail.Extension.Defs
public import Silmaril.Machine.MemInterface.V2.Sail.RaceUB.RA.Defs
public import Silmaril.Machine.MemInterface.V2.X86.Bridge.Thms

/-!
# Nonrecursive mutexes on the Sail memory interface

One successful call is one control effect. Occupied locks have no acquisition
reply. Only the owner can unlock. See the [contract](README.md).
-/

@[expose] public section

namespace Silmaril.Machine.MemInterface.V2.Sail.Mutex

open Silmaril.X86.MemoryModel.Tso
open V2.X86

variable {T S V : Type}

/-- Names can be instantiated by addresses. Neither operation accesses a heap byte. -/
inductive Op where
  | lock (key : Nat)
  | unlock (key : Nat)
  deriving DecidableEq, Repr

abbrev api : Interface := ⟨Op, fun _ => Unit⟩

/-- Retain the issuer even after hiding control ticks. -/
abbrev Event (T : Type) := T × Op

abbrev WordEvent (T : Type) := XEvent T ⊕ Event T

def Op.sync : Op → RaceUB.Sync T
  | .lock k => .acquire k
  | .unlock k => .release k

/-- Every completed mutex call supplies exactly one RaceUB synchronization. -/
def sync (e : Event T) : Option (T × RaceUB.Sync T) := some (e.1, e.2.sync)

def action (e : Event T) : RaceUB.Action T := .sync e.1 e.2.sync

abbrev Owners (T : Type) := Nat → Option T

/-- All issuers are active. Thread lifecycle is outside the mutex interface. -/
def world (owners : Owners T) : RaceUB.Protocol.World T :=
  ⟨fun _ => .active, owners⟩

/-- The existing Sail protocol supplies the ownership test and update. -/
def Transfer [DecidableEq T] (owners : Owners T) (e : Event T) (owners' : Owners T) : Prop :=
  RaceUB.Protocol.next (world owners) e.1 e.2.sync = some (world owners')

structure Locks (T V : Type) where
  owner : Owners T
  published : V

def free (v : V) : Locks T V := ⟨fun _ => none, v⟩

/-- The memory-side effect of a successful ownership transfer. -/
abbrev Visibility (T S V : Type) := T → Op → S → V → S → V → Prop

def extra [DecidableEq T] (vis : Visibility T S V) :
    Control.Handler api T (Event T) (S × Locks T V) :=
  fun t op _ e s u => e = (t, op) ∧ Transfer s.2.owner e u.2.owner ∧
    vis t op s.1 s.2.published u.1 u.2.published

/-- SC writes already update the global memory. -/
def scSync : Visibility T Mem Unit := fun _ _ s _ u _ => u = s

/-- Both linearization points require an empty issuer FIFO. Other threads'
buffers are unrestricted. Independent XFlush ticks can drain pending stores. -/
def tsoSync : Visibility T (XState T) Unit :=
  fun t _ s _ u _ => s.buffer t = [] ∧ u = s

/-- Each mutex accumulates a byte view at each release. -/
abbrev Views := Nat → RA.View

/-- Lock joins the mutex view into the issuer. Unlock joins the issuer
view into the mutex. Use the synchronized RA protocol for both directions. -/
def raSync [DecidableEq T] : Visibility T (RA.State T) Views :=
  fun t op s v u v' =>
    let edge := op.sync.edge t
    let next := (RaceUB.Protocol.RAState.mk s v).transfer edge.1 edge.2
    u = next.bytes ∧ v' = next.mutex

/-- Drop ownership, retaining the exact state of the synchronized RA machine. -/
def raState (s : RA.State T × Locks T Views) : RaceUB.Protocol.RAState T :=
  ⟨s.1, s.2.published⟩

abbrev interface := Extension.sum x86Interface api

abbrev Model (T : Type) := Extension.Extended x86Interface api T (XEvent T) (Event T)

/-- Restrict requests and simulations while retaining the joint state. -/
def forget (T : Type) := Extension.forget x86Interface api T (XEvent T) (Event T)

/-- Vocabulary restriction in the original deterministic and monadic categories. -/
def forgetStep := Extension.forgetStep x86Interface api
def forgetImpl := Extension.forgetImpl x86Interface api

/-- Memory and environment steps preserve the entire lock state. -/
abbrev extend [DecidableEq T] (H : Control.Handler x86Interface T (XEvent T) S)
    (env : S → S → Prop) (vis : Visibility T S V) : Model T where
  base := Extension.frame ⟨S, H, env⟩ (Locks T V)
  extra := extra vis

abbrev sc [DecidableEq T] : Model T := extend Control.sc Control.noEnv scSync
abbrev tso [DecidableEq T] : Model T := extend Control.tso XFlush tsoSync
abbrev ra [DecidableEq T] : Model T := extend RA.handler RA.noEnv raSync

open CategoryTheory in
/-- Embed an SC heap with empty FIFOs. This arrow preserves both kinds of
requests, including the ownership and drainage guards. -/
def scToTso [DecidableEq T] : sc (T := T) ⟶ tso where
  base := {
    fn := fun s => (xembed s.1, s.2)
    handles := fun h => ⟨⟨h.1.1, Bridge.sc_to_tso_handler _ _ _ _ _ h.1.2⟩, h.2⟩
    steps := fun h => h.1.elim }
  extra := fun h => ⟨h.1, h.2.1, rfl, congrArg xembed h.2.2⟩

def scInitial (m : Mem) : Mem × Locks T Unit := (m, free ())
def tsoInitial (m : Mem) : XState T × Locks T Unit := (xembed m, free ())
def raInitial (m : Mem) : RA.State T × Locks T Views := (RA.initial m, free (fun _ _ => 0))

/-- No lifecycle or parking state gates a plain memory offer. -/
def enabled (_ : T) (_ : S × Locks T V) : Prop := True

def scFinal (s : Mem × Locks T Unit) (u : Mem) : Prop := s.1 = u
def tsoFinal (s : XState T × Locks T Unit) (u : Mem) : Prop := s.1 = xembed u
def raFinal (s : RA.State T × Locks T Views) (u : Mem) : Prop := RA.finalMem s.1 = u

/-- At a TSO prefix the owner may still have pending protected stores. -/
def tsoByte (k x : Nat) (s : XState T) (l : Locks T Unit) : Option Byte :=
  (l.owner k).elim (s.memory x) (fun t => viewMem s t x)

/-- Project a visible execution to the ownership protocol. -/
def OwnerStep [DecidableEq T] (w : Owners T) : WordEvent T → Owners T → Prop
  | .inl _, w' => w = w'
  | .inr e, w' => Transfer w e w'

/-- Track one key in a word whose ownership transfers have been validated. -/
def ownerAfter (k : Nat) (o : Option T) : WordEvent T → Option T
  | .inl _ => o
  | .inr (t, .lock j) => if k = j then some t else o
  | .inr (_, .unlock j) => if k = j then none else o

/-- A client discipline checked at issue. Protect one byte, including accesses
that start elsewhere but overlap it. Other bytes need not use this key. -/
def Protected (k x : Nat) (o : Option T) : List (WordEvent T) → Prop
  | [] => True
  | .inl e :: es => (RaceUB.Covers e x → o = some e.thread) ∧ Protected k x o es
  | .inr e :: es => Protected k x (ownerAfter k o (.inr e)) es

/-- Sequential specification for a single protected byte in visible issue order.
A load of the byte must report the last store, or the initial byte. -/
def ByteStep (x : Nat) (v : Option Byte) : WordEvent T → Option Byte → Prop
  | .inl (.load _ a bs), v' => (RA.InSpan a bs.length x → entryByte a bs x = v) ∧ v' = v
  | .inl (.store _ a bs), v' => v' = (entryByte a bs x).or v
  | .inl (.rmw ..), _ => False
  | _, v' => v' = v

/-- A finite safety refinement target. The implementation labels on the right
can denote internal operations or a successful linearization. The projection
must account for residual client control and the abstract joint state. -/
def Refines {Q C F : Type} (M : Model T) (P : Control.Program interface T Q)
    (L : Cslib.LTS C (Control.Tick T (WordEvent T ⊕ F)))
    (project : C → Q × M.base.State) (emit : F → List (WordEvent T)) : Prop :=
  ∀ a es b, Visible.Runs L a es b →
    Visible.Runs (P.run M.handle M.base.env) (project a) (Extension.expand emit es) (project b)

end Silmaril.Machine.MemInterface.V2.Sail.Mutex
