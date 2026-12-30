module

import Lean.Data.Json
import Silmaril.Semantics.SQLite.Relational.Substitution.Defs
-- Observed locally: lean --run could not load the evaluator with the ordinary import alone.
-- For how `meta import` requests executable code, see `Lean.importModulesCore` in Lean/Environment.lean.
meta import Silmaril.Semantics.SQLite.Relational.Substitution.Defs

/-!
# Evaluate the integer filters in `where.sql` after parsing

The input rows are a hand copy of `where.sql` line 2. W00 reads them all
without a predicate. The other reads use the same snapshot and typed literals
(`DbSnapshot`, `Expr.litValue` and `ClosedSelectWhere.eval` in Substitution/Defs.lean).
-/

open Silmaril.SQLite.Relational
open Silmaril.SQLite.Relational.Substitution

private def row (id : Int64) (k : SqlValue) : RowEnv
  | ⟨none, "id"⟩ => some (.integer id)
  | ⟨none, "k"⟩ => some k
  | _ => none

private def snapshot (rows : List RowEnv) : DbSnapshot where
  tableRows
    | "t" => some rows
    | _ => none

private def fixtureRows : List RowEnv :=
  [row 1 (.integer 7), row 2 (.integer 7), row 3 (.integer 9)]

-- The name check holds by construction. In Substitution/Defs.lean, `ClosedSelectWhere.eval` uses
-- `projectRow` to pair names with lookups. We print the requested names even for zero rows.
private def readRow (columns : List String) (cells : List (String × Option SqlValue)) :
    IO (List Int) := do
  unless cells.map Prod.fst == columns do
    throw (IO.userError s!"unexpected projection {cells.map Prod.fst}")
  cells.mapM fun (name, value) => do
    let some (.integer n) := value
      | throw (IO.userError s!"expected an INTEGER in {name}")
    return n.toInt

private def evaluate (db : DbSnapshot) (stmt : ClosedSelectWhere) : IO Unit := do
  match ClosedSelectWhere.eval db stmt with
  | .tableNotFound name => throw (IO.userError s!"missing table {name}")
  | .evalError err => throw (IO.userError s!"filter failed: {repr err}")
  | .ok rows =>
    let values ← rows.mapM (readRow stmt.columns)
    IO.println (Lean.Json.mkObj [
      ("columns", Lean.toJson stmt.columns), ("rows", Lean.toJson values)]).compress

public def main (args : List String) : IO Unit := do
  let fixture := snapshot fixtureRows
  let allRows : ClosedSelectWhere := { tableName := "t", columns := ["id", "k"] }
  if args == ["id,k"] then return ← evaluate fixture allRows
  if args == ["--extra-row"] then
    return ← evaluate (snapshot (fixtureRows ++ [row 5 (.integer 11)])) allRows
  if args == ["--missing-row"] then return ← evaluate (snapshot (fixtureRows.take 2)) allRows
  -- Exercise readRow before JSON encoding, without filtering out the NULL.
  if args == ["--null-k"] then return ← evaluate (snapshot [row 1 .null]) allRows
  let [projection, field, literal] := args
    | throw (IO.userError "expected projection, predicate column and integer")
  unless ["id", "k", "id,k"].contains projection && ["id", "k"].contains field do
    throw (IO.userError "unknown projection or predicate column")
  let some z := literal.toInt? | throw (IO.userError "expected a decimal integer")
  let n := Int64.ofInt z
  unless n.toInt == z do throw (IO.userError "integer outside signed 64-bit range")
  evaluate fixture {
    tableName := "t", columns := projection.splitOn ","
    «where» := some ⟨.comp .eq (.column ⟨none, field⟩) (.litValue (.integer n))⟩ }
