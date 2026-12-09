module

import Lean.Data.Json
import Silmaril.Formats.Csv.Typed.Codecs.Hex.Defs
import Silmaril.Numeric.Ieee754.Decimal
import SqliteCreate.Session.Input

namespace SqliteSession

private def jsonString (s : String) : String := (Lean.Json.str s).compress

-- Lean.Json's Float conversion rounds to six places and drops integral
-- decimals. Use the binary64 formatter for finite REAL cells to preserve
-- precision and distinguish 1.0 from 1. All strings use JSON escaping.
private def cell : Silmaril.Formats.Sqlite.Value → String
  | .null => "null"
  | .integer n => toString n.toInt
  | .real bits => Silmaril.Numeric.Ieee754.Decimal.repr bits
  | .text s => jsonString s
  | .blob bytes =>
    let hex := Silmaril.Formats.Csv.Typed.Codecs.Hex.encode bytes.toList
    (Lean.Json.mkObj [("blob", .str (String.ofList (hex.map fun b => Char.ofNat b.toNat)))]).compress

private def array (items : List String) : String :=
  "[" ++ String.intercalate "," items ++ "]"

private def emit (sql kind detail : String) : IO Unit :=
  IO.println ("{\"sql\":" ++ jsonString sql ++ ",\"kind\":" ++ jsonString kind ++
    ",\"detail\":" ++ detail ++ "}")

private def report (sql : String) : Result → IO Unit
  | .schema => emit sql "ok" (jsonString "schema")
  | .changed n => emit sql "changed" (jsonString (toString n))
  | .rows columns rows =>
    emit sql "rows" ("{\"columns\":" ++ (Lean.toJson columns).compress ++
      ",\"rows\":" ++ array (rows.map fun row => array (row.map cell)) ++ "}")

/-- Process one UTF-8 script against a fresh database. Refuse paths before
reading stdin or accessing the filesystem. A statement error preserves the
whole snapshot, and is reflected in both its JSON line and the exit status. -/
public def run (database : String) : IO Unit := do
  unless database == ":memory:" do
    throw (IO.userError "file sessions are unsupported, use session :memory:")
  let input ← (← IO.getStdin).readToEnd
  if input.contains '\x00' then throw (IO.userError "NUL in SQL input")
  let mut db : Database := {}
  let mut failed := false
  for frame in frames input do
    match frame.parse >>= execute db with
    | .ok (next, result) =>
      db := next
      report frame.sql result
    | .error message =>
      failed := true
      if frame.startsTrigger then
        emit frame.sql "error" (jsonString "triggers are unsupported, batch stopped")
        break
      emit frame.sql "error" (jsonString message)
  if failed then throw (IO.userError "session completed with errors")

end SqliteSession
