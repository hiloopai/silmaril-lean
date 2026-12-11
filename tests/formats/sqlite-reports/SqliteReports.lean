module
import Silmaril.Formats.Sqlite.Integrity.Report.Run
import Silmaril.Formats.Sqlite.Integrity.Fixtures.Defs
import Lean.Data.Json

/-! Native driver for the differential suite. Interpret only the exact DDL
below and the existing integrity fixtures. Never derive diagnostics from SQL
queries or expected results. -/
open Silmaril.Formats Silmaril.Formats.Sqlite.Integrity
open Silmaril.Formats.Sqlite.Integrity.Report

private def interp : Interpretation
  | "CREATE TABLE u(id INTEGER PRIMARY KEY,y)" =>
    some (.table ⟨"u", 2, some 0, [], [], []⟩)
  | "CREATE TABLE a(x INTEGER NOT NULL)" => some (.table ⟨"a", 1, none, [0], [0], []⟩)
  | "CREATE TABLE \"2147483648\"(x INTEGER NOT NULL)" =>
    some (.table ⟨"2147483648", 1, none, [0], [0], []⟩)
  | "CREATE TABLE b(x INTEGER NOT NULL)" => some (.table ⟨"b", 1, none, [0], [0], []⟩)
  | "CREATE TABLE m(x INTEGER,y INTEGER CHECK(y>0))" =>
    some (.table ⟨"m", 2, none, [0,1], [], []⟩)
  | "CREATE INDEX ix ON m(y)" | "CREATE INDEX ix ON m(     y)" | "CREATE INDEX ix ON m(          y)" =>
    some (.index ⟨"ix", "m", [1], false⟩)
  | "CREATE INDEX iy ON m(y)" => some (.index ⟨"iy", "m", [1], false⟩)
  | "CREATE UNIQUE INDEX ix ON m(x)" => some (.index ⟨"ix", "m", [0], true⟩)
  | sql => Fixtures.interp sql

private def schema : Schema where
  interp := interp
  columnNames := fun t => match t.name with
    | "p" => ["id", "c"]
    | "q" => ["id", "p", "s"]
    | "t" => ["id", "n", "x"]
    | "u" => ["id", "y"]
    | "m" => ["x", "y"]
    | _ => ["x"]
  constraints := fun t row =>
    if t.name != "m" then some true
    else match (row.values[1]? : Option Silmaril.Formats.Sqlite.Value) with
      | some .null => some true
      | some (.integer n) => some (n > 0)
      | _ => none

private def render : Result → Lean.Json
  | .error (.unsupported gap) => Lean.Json.mkObj [("unsupported", Lean.toJson gap)]
  | .error (.exhausted n) => Lean.Json.mkObj [("exhausted", Lean.toJson n)]
  | .error (.noSuchTable name) => Lean.Json.mkObj [("error", Lean.toJson ("no such table: " ++ name))]
  | .ok v => Lean.Json.mkObj [
      ("rows", Lean.toJson v.rows), ("total", Lean.toJson v.total),
      ("truncated", Lean.toJson v.truncated)]

private def request (arg : String) : IO Request := do
  if arg = "default" then return {}
  if arg = "all" then return { budget := .unlimited }
  if arg.startsWith "@" then return { table := some (arg.drop 1).toString }
  if let some req := integer? arg then return req
  throw (IO.userError "expected default, all, @TABLE or a signed integer token")

/-- Test-only driver. The caller supplies a closed snapshot. -/
public def main (args : List String) : IO Unit := do
  let path :: mode :: args := args |
    throw (IO.userError "expected SNAPSHOT quick_check|integrity_check REQUEST...")
  let p ← match mode with
    | "quick_check" => pure Profile.quick
    | "integrity_check" => pure Profile.full
    | _ => throw (IO.userError "unknown profile")
  let file : Bytes := ⟨← IO.FS.readBinFile path⟩
  for arg in args do
    let result ← if arg = "short" then
        pure (run schema file p {} (some (file.length - 1)))
      else do
        let req ← request arg
        pure (run schema file p req)
    IO.println (render result).compress
