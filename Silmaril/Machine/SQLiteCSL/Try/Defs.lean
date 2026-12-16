module

public import Silmaril.Machine.SQLiteCSL.Mutex.Thms

/-! # Result-sensitive SQLite try-lock -/

@[expose] public section
namespace Silmaril.Machine.SQLiteCSL.Try

open Silmaril.SSA.SeparationInstitution (Process)
open Silmaril.Logic.Separation.FirstOrder
open MemInterface.V2.Sail.SQLiteMutex

/-- Attempts return a status even when try-lock support is absent. -/
def call (V : Type) (supported : Bool) (p : Handle) (t : Nat) :
    Process (resource V) (State Nat) Status where
  Control := Option Status
  start := none
  exits c r := c = some r
  fault c s _ := c = none ∧ Mutex.bad (step (.locking supported) true s t (.attempt p))
  step c s w c' u v := c = none ∧ v = w ∧ ∃ r e, c' = some r ∧
    step (.locking supported) true s t (.attempt p) = .done r e ∧ u = e.apply

def response {V : Type} (P Q : Set (Store V)) : Status → Set (Store V)
  | .ok => Q
  | .busy => P

end Silmaril.Machine.SQLiteCSL.Try
