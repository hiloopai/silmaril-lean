module

public import Silmaril.Servers.Redis.History.Defs

@[expose] public section

namespace Silmaril.Servers.Redis.Trace

local instance {Req : Type} (history : History Req) : Decidable history.Valid := by
  unfold History.Valid
  infer_instance

instance (earlier later : Invocation) : Decidable (earlier.Precedes later) := by
  unfold Invocation.Precedes
  infer_instance

/-- Decode zero-based indices into the current remaining history. Erasing a choice preserves
the relative order of the remaining entries. A request is enabled if no request left after its
removal precedes it. Success consumes both lists exactly. -/
def scheduleBy? {Call : Type} (precedes : Call → Call → Prop) [DecidableRel precedes] :
    List Call → List Nat → Option (List Call)
  | [], [] => some []
  | _ :: _, [] => none
  | remaining, index :: choices =>
    match List.splitAt index remaining with
    | (_, []) => none
    | (before, first :: after) =>
      let rest := before ++ after
      if ∀ later ∈ rest, ¬ precedes later first then
        (scheduleBy? precedes rest choices).map (first :: ·)
      else none

/-- Decode a real-time choice trace. Use `run` to validate the completed history as well. -/
def schedule? : History → List Nat → Option History :=
  scheduleBy? Invocation.Precedes

instance {Req : Type} (earlier later : Invocation Req) :
    Decidable (earlier.ClientBefore later) := by
  unfold Invocation.ClientBefore
  infer_instance

/-- Validate a completed history and decode choices subject to client program order. -/
def scSchedule? {Req : Type} (history : History Req) (choices : List Nat) : Option (History Req) :=
  if history.Valid then scheduleBy? Invocation.ClientBefore history choices else none

/-- Validate the completed history and the entire choice trace, then execute the selected
commands. The initial and ending stores are executable lookup functions. A run from
`Store.empty` builds its ending store by finite functional updates. -/
def run (store : Store) (history : History) (choices : List Nat) : Option Observation :=
  if history.Valid then
    (schedule? history choices).map fun order =>
      Redis.run store (order.map fun request => (request.id, request.command))
  else none

end Silmaril.Servers.Redis.Trace

end
