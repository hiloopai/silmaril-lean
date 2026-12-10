module

meta import Silmaril.Semantics.SQLite.Relational.ForeignKey.Incremental.Examples
meta import Lean.Data.Json

open Silmaril.SQLite.Relational.ForeignKey.Examples

#eval
  IO.println (Lean.Json.mkObj [
    ("edits", Lean.toJson [[additions.delta, repair.delta, repair.reverse.delta,
      if incrementalRepair.isSome then 1 else 0]]),
    ("names", Lean.toJson nameCases),
    ("indices", Lean.toJson indexCases),
    ("scalars", Lean.toJson scalarCases),
    ("actions", Lean.toJson actionCases)]).compress
