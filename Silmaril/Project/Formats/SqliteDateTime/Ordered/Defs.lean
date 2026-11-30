module

public import Silmaril.Formats.Sqlite.DateTime.Effects.SQL.Defs
public import Silmaril.Project.Formats.SqliteDateTime.Defs

/-! # Ordered SQLite datetime observations

The signature exposes scalar function names. Clock and timezone requests,
including those from the `localtime` and `utc` modifiers, are interpreted by
the context of each call.
-/

@[expose] public section

namespace Silmaril.Project.Formats.SqliteDateTime.Ordered

open Silmaril.Formats.Sqlite.DateTime
open Silmaril.Formats.Sqlite.DateTime.Effects
open Silmaril.Machine.SQLite.DateTime.Institution

/-- The source policy, incoming execution cache and interpretation of host requests. -/
structure Context (Host : Type) where
  policy : SQL.Context
  cache : ClockCache
  initial : Host
  allows : Interaction.Allows Host

/-- A completed source call, including replies in order and both outgoing states. -/
structure Completed (Host : Type) where
  trace : List Event
  result : EvalResult
  cache : ClockCache
  final : Host

def Context.Runs {Host : Type} (context : Context Host) (f : FunctionName) (args : Call f)
    (completed : Completed Host) : Prop :=
  Interaction.Runs context.allows (SQL.eval context.policy context.cache (dispatch f) args)
    context.initial completed.trace (completed.result, completed.cache) completed.final

/-- A SQL observation is admitted exactly when some completed call yields it. -/
def model {Host : Type} (S : Signature) : Model S (Context Host) Call Outcome :=
  Model.ofEvaluator S fun f context args outcome =>
    ∃ completed, context.Runs f args completed ∧ observe completed.result = some outcome

end Silmaril.Project.Formats.SqliteDateTime.Ordered
