module

meta import Silmaril.Semantics.SQLite.Relational.ForeignKey.Examples
meta import Lean.Data.Json

open Silmaril.SQLite.Relational.ForeignKey.Examples

#eval
  IO.println (Lean.Json.mkObj [
    ("names", Lean.toJson nameCases),
    ("indices", Lean.toJson indexCases),
    ("scalars", Lean.toJson scalarCases),
    ("actions", Lean.toJson actionCases)]).compress
