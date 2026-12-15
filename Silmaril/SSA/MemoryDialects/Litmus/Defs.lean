module

public import Silmaril.SSA.MemoryDialects.Ladder.Defs
public import Silmaril.Semantics.Brookes.Defs

/-! # Finite SC replay and litmus words -/

@[expose] public section
namespace Silmaril.SSA.MemoryDialects

variable {V : Type} [DecidableEq V]

/-- Successful SC issue for a prescribed reply. -/
def World.issue? (s : World V) : Event V → Option (World V)
  | .cell t a k =>
    if (s.control.thread t).live && k.accepts (s.control.atomic a)
    then (k.effect (s.heap a)).map (s.put a) else none
  | .sync t op =>
    match s.control.step t op with
    | .ok c => some { s with control := c }
    | .wait | .fault => none

def World.replay? (s : World V) : List (Event V) → Option (World V)
  | [] => some s
  | e :: es => (s.issue? e).bind (fun s' => s'.replay? es)

namespace Litmus

/-- Two initialized ordinary cells, plus room for allocation.
Address 2 is reserved for an atomic cell. -/
def start : World Nat :=
  World.initial (fun a => if a < 2 then some 0 else none) (fun a => decide (a = 2))

def forks : List (Event Nat) := [.sync 0 (.fork 1), .sync 0 (.fork 2)]

def pool : World Nat := (start.replay? forks).getD start

def left : List (Event Nat) := [.cell 0 0 (.write 1), .cell 0 1 (.read 0)]
def right : List (Event Nat) := [.cell 1 1 (.write 1), .cell 1 0 (.read 0)]

/-- Each participant stores before loading. Both loads return zero. -/
def sb := left ++ right

/-- Two different observers, in this visible order. -/
def splitRead : List (Event Nat) :=
  [.cell 0 0 (.write 1), .cell 1 0 (.read 1), .cell 2 0 (.read 0)]

/-- Publication through an ordinary flag. No explicit synchronization. -/
def messagePassing : List (Event Nat) :=
  [.cell 0 0 (.write 1), .cell 0 1 (.write 1), .cell 1 1 (.read 1), .cell 1 0 (.read 0)]

def invented : List (Event Nat) := [.cell 0 0 (.write 1), .cell 1 0 (.read 42)]

def writers : List (Event Nat) := [.cell 0 0 (.write 1), .cell 1 0 (.write 1)]

/-- The returning child and the mutex both transfer the cell. -/
def handoff (reply : Nat) : List (Event Nat) :=
  [.cell 0 3 (.alloc 7), .sync 0 (.newLock 0), .sync 0 (.fork 1),
   .sync 0 (.acquire 0), .cell 0 3 (.write 8), .sync 0 (.release 0),
   .sync 1 (.acquire 0), .cell 1 3 (.read reply), .cell 1 3 (.write 9),
   .sync 1 (.release 0), .sync 1 (.destroy 0), .sync 1 .finish, .sync 0 (.join 1),
   .cell 0 3 (.read 9), .sync 0 .finish]

end Litmus
end Silmaril.SSA.MemoryDialects
