module

meta import Silmaril.Semantics.SQLite.Relational.ForeignKey.Incremental.Examples
meta import Lean.Data.Json
meta import Silmaril.Semantics.SQLite.Relational.ForeignKey.Statement.Planned.Examples
meta import Silmaril.Semantics.SQLite.Relational.ForeignKey.IntegerWrites.Composite.Sibling.Examples

open Silmaril.SQLite.Relational.ForeignKey.Examples

private meta def statementCase (k : Nat) : Lean.Json :=
  let t := ThreeEdges.plannedAttempt k
  Lean.Json.mkObj [
    ("key", Lean.toJson k),
    ("before", Lean.toJson (ThreeEdges.counts 1)),
    ("candidate", Lean.toJson (ThreeEdges.counts k)),
    ("accepted", Lean.toJson t.isSome),
    ("commit", Lean.toJson (t.map fun s => s.commit.isSome))]

namespace Silmaril.SQLite.Relational.ForeignKey.IntegerWrites.Composite.Sibling

private meta def rows {b : Bool} (rs : List (TableRow model (schema b))) : Lean.Json :=
  Lean.toJson (rs.map fun r =>
    [some (show Int64 from r.rowId).toInt, (values r).1.map Int64.toInt,
      (values r).2.map Int64.toInt])

-- Export the filters proved exact for both orders. The schedule is proof-only.
meta def siblingCases : Lean.Json :=
  let d := Examples.fixture
  let cases := ([1, 3, 99] : List Int64).map fun id =>
    Lean.Json.mkObj [
      ("id", Lean.toJson id.toInt),
      ("p", rows (d.p.rows.filter fun p => !target id p)),
      ("c", rows (d.c.rows.filter fun c => !removed d id c))]
  Lean.Json.mkObj [("p", rows d.p.rows), ("c", rows d.c.rows), ("cases", Lean.toJson cases)]

end Silmaril.SQLite.Relational.ForeignKey.IntegerWrites.Composite.Sibling

#eval
  IO.println (Lean.Json.mkObj [
    ("edits", Lean.toJson [[additions.delta, repair.delta, repair.reverse.delta,
      if incrementalRepair.isSome then 1 else 0]]),
    ("names", Lean.toJson nameCases),
    ("indices", Lean.toJson indexCases),
    ("scalars", Lean.toJson scalarCases),
    ("statements", Lean.toJson ([2, 3, 0].map statementCase)),
    ("siblings", Silmaril.SQLite.Relational.ForeignKey.IntegerWrites.Composite.Sibling.siblingCases),
    ("actions", Lean.toJson actionCases)]).compress
