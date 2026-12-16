module

public import Silmaril.Machine.MemInterface.V2.Sail.Alloc.Defs
public import Silmaril.Machine.MemInterface.V2.Sail.Mutex.Defs

/-! # Scheduled calls, restriction, and a shared SC heap protected by a Sail lock -/

@[expose] public section

namespace Silmaril.Machine.MemInterface.V2.Sail.Alloc

open CategoryTheory Silmaril.X86.MemoryModel.Tso

variable {I : Interface.{0, 0}} {T E S : Type}

/-- Keep the issuer, original call (including integer width) and typed reply. -/
abbrev Record (I : Interface.{0, 0}) (T : Type) := T × ((c : I.Cmd) × I.Reply c)
abbrev Event := Record api

/-- A closed guard has no reply. UB replies mark the first invalid operation.
The scheduler or client must stop defined execution at that marker. -/
def handler (p : Policy) (get : S → Heap) (put : S → Heap → S)
    (ready : T → Op → S → Prop) : Control.Handler api T (Event T) S :=
  fun t op r e s u => ready t op s ∧ e = (t, ⟨op, r⟩) ∧
    ∃ c, p.Allows op.request c ∧
      let out := step (get s) c op
      r = out.1 ∧ u = put s out.2

abbrev Model (I : Interface.{0, 0}) (T E : Type) :=
  Extension.Extended I api T E (Event T)

def attach (p : Policy) (M : Extension.Model I T E)
    (get : M.State → Heap) (put : M.State → Heap → M.State)
    (ready : T → Op → M.State → Prop) : Model I T E :=
  ⟨M, handler p get put ready⟩

def forget (I : Interface.{0, 0}) (T E : Type) := Extension.forget I api T E (Event T)

def forgetCalloc (I : Interface.{0, 0}) (T E : Type) :=
  Extension.forget I callocAPI T E (Record callocAPI T)

/-- Bundle both tagged handlers so another extension can share the state. -/
def combined {A : Interface.{0, 0}} {F : Type} (M : Extension.Extended I A T E F) :
    Extension.Model (Extension.sum I A) T (E ⊕ F) :=
  ⟨M.base.State, M.handle, M.base.env⟩

def addCalloc (p : Policy) (M : Extension.Model I T E)
    (get : M.State → Heap) (put : M.State → Heap → M.State)
    (ready : T → ArraySize → M.State → Prop) :
    Extension.Extended I callocAPI T E (Record callocAPI T) where
  base := M
  extra t a r e s u := ready t a s ∧ e = (t, ⟨a, r⟩) ∧
    ∃ c, let out := calloc p (get s) c a
         r = out.1 ∧ u = put s out.2

/-- Sequentially consistent checked byte operations. No pending stores. -/
def checked (u : Unwritten) (T : Type) : Extension.Model memory T (Record memory T) where
  State := Heap
  handle t op r e s v := e = (t, ⟨op, r⟩) ∧ ∃ b, access u s b op = (r, v)
  env _ _ := False

def heapModel (p : Policy) (T : Type) :=
  attach p (checked p.unwritten T) id (fun _ h => h) (fun _ _ _ => True)

def arrayModel (p : Policy) (T : Type) :=
  addCalloc p (combined (heapModel p T)) id (fun _ h => h) (fun _ _ _ => True)

/-- Structural sufficient conditions for inclusion of allocation choices.
The base model, including its unwritten-byte semantics, is held fixed. -/
def Policy.Narrower (p q : Policy) : Prop :=
  q.alignment ∣ p.alignment ∧ p.maxRequest ≤ q.maxRequest ∧ p.sizeRule.rank ≤ q.sizeRule.rank

/-! ## A concrete guarded memory and lock model -/

abbrev Locked (T : Type) := (Mem × Mutex.Locks T Unit) × Table

def getLocked (s : Locked T) : Heap := ⟨s.1.1, s.2⟩

def putLocked (s : Locked T) (h : Heap) : Locked T := ((h.bytes, s.1.2), h.table)

def owns (k : Nat) (t : T) (s : Locked T) : Prop := s.1.2.owner k = some t

/-- The client supplies the actual provenance for a raw memory instruction.
Searching the table by numeric address would resurrect stale aliases. -/
def authorized (k : Nat) (t : T) (s : Locked T) (r : Ref) (mode : Mode)
    (addr width : Nat) : Prop :=
  owns k t s ∧ r.address = addr ∧ ∃ b, (getLocked s).check r mode width = .ok b

def gate (k : Nat) (t : T) (s : Locked T) (r : Ref) : XEvent T → Prop
  | .load _ a bs => authorized k t s r .read a bs.length
  | .store _ a bs => authorized k t s r .write a bs.length
  | .fence _ => True
  | .rmw .. => False

/-- Keep the original SC and mutex relations. Raw memory operations are
restricted to authorized spans. Lock transfers leave the table unchanged. -/
def protectedSC [DecidableEq T] (k : Nat) (ticket : T → V2.X86.x86Interface.Cmd → Ref) :
    Mutex.Model T where
  base := {
    State := Locked T
    handle t c r e s u := gate k t s (ticket t c) e ∧
      Mutex.sc.base.handle t c r e s.1 u.1 ∧ s.2 = u.2
    env s u := Mutex.sc.base.env s.1 u.1 ∧ s.2 = u.2 }
  extra t c r e s u := Mutex.sc.extra t c r e s.1 u.1 ∧ s.2 = u.2

/-- Forget metadata on memory/lock steps. Allocation can change the heap
and is deliberately outside the domain of this simulation. -/
def projectSC [DecidableEq T] (k : Nat) (ticket : T → V2.X86.x86Interface.Cmd → Ref) :
    protectedSC k ticket ⟶ Mutex.sc where
  base := ⟨Prod.fst, fun h => h.2.1, fun h => h.1⟩
  extra := fun h => h.1

def lockedSC [DecidableEq T] (p : Policy) (k : Nat)
    (ticket : T → V2.X86.x86Interface.Cmd → Ref) :=
  attach p (combined (protectedSC k ticket)) getLocked putLocked (fun t _ => owns k t)

end Silmaril.Machine.MemInterface.V2.Sail.Alloc
