module

public import Silmaril.SSA.SeparationInstitution.Thms
public import Silmaril.Logic.Separation.FirstOrder.Defs
public import Silmaril.Machine.MemInterface.V2.Sail.SQLiteMutex.Dialect.Thms
public import Mathlib.Data.Nat.Pairing

/-! # Ownership for SQLite's locking backend

Tickets use logical slots above the client's data. They do not add any
edits to Sail. See [the protocol](README.md).
-/

@[expose] public section
namespace Silmaril.Machine.SQLiteCSL.Mutex

open Silmaril.SSA.SeparationInstitution (Process)
open Silmaril.Logic.Separation.FirstOrder
open MemInterface.V2.Sail.SQLiteMutex

variable {V : Type}

abbrev Owner := Option (Nat × Nat)

def slot (kind : Kind) : Owner → Slot Nat
  | none => .idle kind
  | some (t, extra) => .held kind t extra

def depth (o : Owner) (t : Nat) : Nat :=
  match o with
  | none => 0
  | some (u, extra) => if u = t then extra + 1 else 0

structure Lock (V : Type) where
  key : Nat
  kind : Kind
  base : Nat
  mark : V

variable (l : Lock V)

/-- Exactly one valid depth per thread can be owned outside the bank. -/
def ticket (t n : Nat) : Set (Store V) := {singleton (l.base + Nat.pair t n) l.mark}

/-- The bank occupies every other depth. Saturating thread t closes its last hole. -/
def gates (o : Owner) (closed : Option Nat := none) : Store V := fun k =>
  let p := Nat.unpair (k - l.base)
  if l.base ≤ k ∧ (closed = some p.1 ∨ p.2 ≠ depth o p.1) then some l.mark else none

def payload (L : Set (Store V)) (o : Owner) : Set (Store V) :=
  if o = none then L else {(resource V).unit}

def bank (L : Set (Store V)) (s : State Nat) : Set (Store V) :=
  {w | ∃ o, s.slot l.key = slot l.kind o ∧
    w ∈ (resource V).sep {gates l o} (payload L o)}

/-- Blocked calls have no fault and no transition. UB and diagnostic errors fault. -/
def bad {s : State Nat} {t α} : Outcome s t α → Prop
  | .ub _ | .error _ => True
  | .done .. | .blocked => False

/-- Use Sail's interpreter directly. The whole logical store is unchanged. -/
def call (V : Type) (t : Nat) (op : Op) : Process (resource V) (State Nat) Unit :=
  .atomic (fun s _ => bad (step (.locking true) true s t op))
    (fun s w u v => v = w ∧ ∃ r e, step (.locking true) true s t op = .done r e ∧ u = e.apply)

def enter (t : Nat) := call V t (.enter (some l.key))
def leave (t : Nat) := call V t (.leave (some l.key))

def critical (t : Nat) (body : Process (resource V) (State Nat) Unit) :=
  (enter l t).seq (body.seq (leave l t))

end Silmaril.Machine.SQLiteCSL.Mutex
