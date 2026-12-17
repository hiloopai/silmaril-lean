module

public import Silmaril.Wasm.Execution.ForthEngine.Source.Defs
public import Silmaril.Wasm.Execution.ForthEngine.Session.Engine.Defs

/-! # Setup batches for compiled resident Forth programs -/

@[expose] public section
namespace Silmaril.Wasm.Execution.ForthEngine.Source.Session

open ForthEngine.Session (Reply Transition)
open ForthEngine.Session.Engine (Cmd)

/-- Append in compiler order. Only reset discards the previous program. -/
def load (r : Resident) : List Cmd :=
  .basic .reset :: r.code.map (fun w => .basic (.append w))

/-- Registration is an explicit operation on the same instance. -/
def prepare (r : Resident) (registered : Bool) : List Cmd :=
  if registered then .initialize :: load r else load r

/-- Supply arguments deepest first, above the old stack. -/
def enterAt (pc : Cell) (inputs : List Cell) : List Cmd :=
  inputs.map (fun x => .basic (.push x)) ++ [.basic (.enter pc)]

/-- Resolve the name before issuing even the first push. No name selects main. -/
def enter? (r : Resident) (name : Option String) (inputs : List Cell) : Option (List Cmd) := do
  let pc ← match name with
    | none => some r.entry
    | some n => r.entry? n
  return enterAt pc inputs

def ack : Reply := .done (Run.status 0)

/-- A setup batch stops on the first reply other than an i32 zero.
The remaining commands include the one that failed. -/
inductive Outcome where
  | ready
  | stopped (reply : Reply) (remaining : List Cmd)
  deriving DecidableEq, Repr

variable {S : Type}

/-- `none` means that an invocation produced no reply within the budget.
A completed fault, trap, throw or rejection retains the returned state. -/
def submit? (send : S → Cmd → Option (S × Reply)) : S → List Cmd → Option (S × Outcome)
  | s, [] => some (s, .ready)
  | s, q :: qs => do
    let (t, r) ← send s q
    if r = ack then submit? send t qs else return (t, .stopped r (q :: qs))

/-- Independent, reply-directed behavior. Successful prefix commands commit
even if a later request fails. -/
inductive Submitted (send : Transition S Cmd Reply) : S → List Cmd → S → Outcome → Prop where
  | nil (s) : Submitted send s [] s .ready
  | more {s q t qs u result} : send s q t ack → Submitted send t qs u result →
      Submitted send s (q :: qs) u result
  | stop {s q t r qs} : send s q t r → r ≠ ack →
      Submitted send s (q :: qs) t (.stopped r (q :: qs))

end Silmaril.Wasm.Execution.ForthEngine.Source.Session
