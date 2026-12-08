module

import Lean.Data.Json
import Silmaril.Formats.Csv.Typed.Codecs.Hex.Defs
import Silmaril.Numeric.Ieee754.Decimal
import SqliteSession.Input

namespace SqliteSession

open Silmaril.Machine.SQLite.Session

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

/-- Stage a complete frame. Controls have no DDL/CRUD result. Snapshots
include schema and store. The connection's allocation floor survives rollback
so even a rolled-back CREATE cannot recycle a root. -/
private def prepare (s : Savepoint.State Database) (rootFloor : Nat) (frame : Frame) :
    Except String (Savepoint.Plan Database × Option Result) := do
  match ← frame.parseSession with
  | .inl cmd => return (← s.control cmd, none)
  | .inr stmt =>
    if let .select .. := stmt then
      let (_, result) ← execute s.visible stmt
      return (.local s, some result)
    let (plan, result) ← s.statement fun db =>
      match stmt with
      | .create .. => execute { db with nextRoot := rootFloor } stmt
      | _ => execute db stmt
    -- UPDATE and DELETE of absent keys leave the database untouched.
    if let .changed 0 := result then return (.local s, some result)
    return (plan, some result)

/-- Process one UTF-8 script against a fresh database. Refuse paths before
reading stdin or accessing the filesystem. A statement error preserves the
whole snapshot, and is reflected in both its JSON line and the exit status. -/
public def run (database : String) : IO Unit := do
  unless database == ":memory:" do
    throw (IO.userError "file sessions are unsupported, use session :memory:")
  let input ← (← IO.getStdin).readToEnd
  if input.contains '\x00' then throw (IO.userError "NUL in SQL input")
  let mut session : Savepoint.State Database := { committed := {} }
  let mut rootFloor := session.visible.nextRoot
  let mut failed := false
  for frame in frames input do
    match prepare session rootFloor frame with
    | .ok (plan, result) =>
      session := plan.inMemory
      rootFloor := max rootFloor session.visible.nextRoot
      match result with
      | none => emit frame.sql "ok" (jsonString "transaction")
      | some r => report frame.sql r
    | .error message =>
      failed := true
      if frame.startsTrigger then
        emit frame.sql "error" (jsonString "triggers are unsupported, batch stopped")
        break
      emit frame.sql "error" (jsonString message)
  -- Closing the in-memory connection drops the stack and any pending
  -- edits. EOF (or a trigger stop) never synthesizes a commit or a result.
  if failed then throw (IO.userError "session completed with errors")

end SqliteSession
