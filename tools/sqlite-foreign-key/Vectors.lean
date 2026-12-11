module

meta import Silmaril.Semantics.SQLite.Relational.ForeignKey.Incremental.Examples
meta import Lean.Data.Json
meta import Silmaril.Semantics.SQLite.Relational.ForeignKey.Statement.Planned.Examples

open Silmaril.SQLite.Relational.ForeignKey.Examples

private meta def statementCase (k : Nat) : Lean.Json :=
  let t := ThreeEdges.plannedAttempt k
  Lean.Json.mkObj [
    ("key", Lean.toJson k),
    ("before", Lean.toJson (ThreeEdges.counts 1)),
    ("candidate", Lean.toJson (ThreeEdges.counts k)),
    ("accepted", Lean.toJson t.isSome),
    ("commit", Lean.toJson (t.map fun s => s.commit.isSome))]

#eval
  IO.println (Lean.Json.mkObj [
    ("edits", Lean.toJson [[additions.delta, repair.delta, repair.reverse.delta,
      if incrementalRepair.isSome then 1 else 0]]),
    ("names", Lean.toJson nameCases),
    ("indices", Lean.toJson indexCases),
    ("scalars", Lean.toJson scalarCases),
    ("statements", Lean.toJson ([2, 3, 0].map statementCase)),
    ("actions", Lean.toJson actionCases)]).compress
