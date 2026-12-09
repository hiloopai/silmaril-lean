module

import Lean.Data.Json
import Silmaril.Formats.Csv.Typed.Codecs.Hex.Defs
import Silmaril.Numeric.Ieee754.Decimal
import SqliteSession.Core
import SqliteSession.SnapshotFile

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

private def render (sql : String) : Core.Response → IO Unit
  | .ok none => emit sql "ok" (jsonString "transaction")
  | .ok (some result) => report sql result
  | .error message => emit sql "error" (jsonString message)

/-- A missing path starts with no tables and stays absent until publication.
Check framing before accessing any path. Memory bypasses file admission. -/
public def run (database : String) : IO Unit := do
  let input ← (← IO.getStdin).readToEnd
  let batch ← IO.ofExcept (frames input)
  let failed ← if database == ":memory:" then
    Core.runBatch Core.memory {} batch (fun _ => pure (.ok ())) (id : String → String) render
  else do
    let (bytes, publish) ← SnapshotFile.connect ⟨database⟩
    let initial ← IO.ofExcept (Core.Packed.start bytes)
    Core.runBatch Core.packed initial batch (fun candidate => (publish candidate.bytes).toBaseIO)
      (fun e => s!"publication failed: {e}") render
  if failed then throw (IO.userError "session completed with errors")

end SqliteSession
