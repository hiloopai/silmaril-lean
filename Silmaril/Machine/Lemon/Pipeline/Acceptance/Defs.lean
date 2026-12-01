module

public import Silmaril.Formats.Lemon.Runtime.Actions.Defs

/-! Relate the Lemon event report to the ordered action receipts of a push. -/

@[expose] public section
namespace Silmaril.Machine.Lemon.Pipeline

open Silmaril.Formats.Lemon.Runtime

variable {Context Extra K S Rule Minor Value World O : Type}

/-- A receipt accounts for its lifecycle marker followed by its own effects. -/
def actionEvents (call : Actions.Receipt Context Extra K S Rule Minor Value World O) :
    List (Event S Rule O) :=
  let marker :=
    match call.request with
    | .reduce _ _ rule _ _ => .reduce rule
    | .accept .. => .accept
    | .syntaxError .. => .syntaxError
    | .discardInput .. => .discardInput
    | .overflow .. => .overflow
    | .discard _ _ entry => .discard entry.major
  marker :: call.events.map Event.effect

/-- Shifts are parser transitions. All action markers and their effects in
the report occur in the order of the matched provider receipts. -/
def ObservesActions (calls : List (Actions.Receipt Context Extra K S Rule Minor Value World O))
    (events : List (Event S Rule O)) : Prop :=
  events.filter (fun | .shift _ => false | _ => true) = calls.flatMap actionEvents

end Silmaril.Machine.Lemon.Pipeline
