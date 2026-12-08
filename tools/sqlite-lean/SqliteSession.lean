module

import Lean.Data.Json
import Silmaril.Formats.Sqlite.File.WriteProfile.Checked.Defs
import Silmaril.Formats.Sqlite.Shell.Defs

open Silmaril.Formats.Sqlite
open Silmaril.Formats.Sqlite.WriteProfile

namespace SqliteSession

/-! ## SQL parsing for the session profile

The session accepts the same `SELECT` forms as the reader, plus:
- `INSERT INTO sample VALUES (<id>, <amount>);`
- `UPDATE sample SET amount=<amount> WHERE id=<id>;`
- `DELETE FROM sample WHERE id=<id>;`
- `BEGIN;` / `COMMIT;` / `ROLLBACK;`
-/

private def stripLeadingWhitespace (s : String) : String :=
  String.ofList (s.toList.dropWhile Char.isWhitespace)

private def stripTrailingWhitespace (s : String) : String :=
  String.ofList (s.toList.reverse.dropWhile Char.isWhitespace).reverse

private def stripWhitespace (s : String) : String :=
  stripLeadingWhitespace (stripTrailingWhitespace s)

private def tokenize (sql : String) : List String :=
  let separated := sql.toLower
    |>.replace "," " , " |>.replace "(" " ( " |>.replace ")" " ) "
    |>.replace "=" " = " |>.replace ";" " ; "
  ((separated.map fun c => if c.isWhitespace then ' ' else c).splitOn " ")
    |>.filter (! ·.isEmpty)

private def stripTrailingSemicolon (words : List String) : List String :=
  match words.reverse with
  | ";" :: rest => rest.reverse
  | _ => words

private def parseCommand? (sql : String) : Option Command := do
  let words := stripTrailingSemicolon (tokenize sql)
  match words with
  | ["begin"] => some .begin
  | ["commit"] => some .commit
  | ["rollback"] => some .rollback
  | "insert" :: "into" :: "sample" :: "values" :: "(" :: idText :: "," :: amountText :: ")" :: [] => do
    let id ← Shell.signed64? idText
    if amountText == "null" then
      some (.edit (.insert (.integer id) .null))
    else
      let amount ← Shell.signed64? amountText
      some (.edit (.insert (.integer id) (.integer amount)))
  | "update" :: "sample" :: "set" :: "amount" :: "=" :: amountText :: "where" :: "id" :: "=" :: idText :: [] => do
    let id ← Shell.signed64? idText
    if amountText == "null" then
      some (.edit (.update (.integer id) .null))
    else
      let amount ← Shell.signed64? amountText
      some (.edit (.update (.integer id) (.integer amount)))
  | "delete" :: "from" :: "sample" :: "where" :: "id" :: "=" :: idText :: [] => do
    let id ← Shell.signed64? idText
    some (.edit (.delete (.integer id)))
  | _ => none

inductive SessionCommand where
  | query (sql : String)
  | write (command : Command) (sql : String)

def classifyStatement? (sql : String) : Option SessionCommand :=
  if (stripLeadingWhitespace sql).toLower.startsWith "select" then
    some (.query sql)
  else
    (parseCommand? sql).map fun command => .write command sql

/-! ## Persistence: write and re-read through the same profile -/

/-- Write the current committed snapshot to a file, then re-read and validate
that the read-back produces the same table. The checked encoder already verifies
the internal round-trip; this exercises the actual file I/O path. -/
def persist (path : System.FilePath) (snapshot : Snapshot) : IO Unit := do
  let bytes ← IO.ofExcept ((Image.Checked.encode snapshot).mapError reprStr)
  IO.FS.withFile path .write fun handle => do
    handle.write bytes.data
    handle.flush
  -- Read back the persisted file to verify round-trip through file I/O
  let readback ← IO.FS.withFile path .read fun handle =>
    handle.read (bytes.length + 1 : Nat).toUSize
  unless readback.size == bytes.length do
    throw (IO.userError "persistence round-trip: size mismatch after write")
  unless readback == bytes.data do
    throw (IO.userError "persistence round-trip: content mismatch after write")

/-- Open an existing database and extract rows as WriteProfile.Snapshot. Returns
none if the file does not exist. -/
def openExisting (path : System.FilePath) : IO (Option Snapshot) := do
  if !(← path.pathExists) then return none
  let metadata ← path.metadata
  unless metadata.type == .file && metadata.byteSize == 1024 do
    throw (IO.userError "expected a regular 1024-byte database")
  let bytes ← IO.FS.withFile path .read fun file => file.read 1025
  unless bytes.size == 1024 do throw (IO.userError "file size changed during read")
  let source : Silmaril.Formats.Bytes := ⟨bytes⟩
  let some table := TableLeaf.open? source
    | throw (IO.userError "malformed or unsupported SQLite image")
  -- Reconstruct Snapshot from the table's entries
  let rows ← table.entries.mapM fun entry => do
    match entry with
    | (key, [.integer id, .integer amount]) =>
      unless id.toInt == key do throw (IO.userError "rowid mismatch in table leaf")
      pure (Row.mk id amount)
    | _ => throw (IO.userError "unexpected row shape in table leaf")
  -- Verify uniqueness for the type constraint
  if h : (rows.map Row.id).Nodup then
    pure (some ⟨rows, h⟩)
  else
    throw (IO.userError "duplicate rowids in table leaf")

/-! ## Session execution -/

def emitLine (fields : List (String × Lean.Json)) : IO Unit :=
  IO.println (Lean.Json.mkObj fields).compress

def runSelect (state : State) (sql : String) : IO Unit := do
  let some query := Shell.parse? sql | throw (IO.userError "unsupported SELECT")
  let result ← IO.ofExcept (Shell.execute state.visible.readTable query)
  let detail := Lean.Json.mkObj [
    ("columns", Lean.toJson result.columns), ("rows", Lean.toJson result.rows)]
  emitLine [("sql", sql), ("kind", "rows"), ("detail", detail)]

def runWrite (state : State) (command : Command) (sql : String) :
    IO (State × Bool) := do
  let outcome := step state command
  match outcome.result with
  | .ok (.changed count) =>
    emitLine [("sql", sql), ("kind", "changed"), ("detail", toString count)]
    pure (outcome.state, false)
  | .ok .transaction =>
    emitLine [("sql", sql), ("kind", "ok"), ("detail", "transaction")]
    pure (outcome.state, false)
  | .error error =>
    emitLine [("sql", sql), ("kind", "error"), ("detail", reprStr error)]
    pure (outcome.state, true)

/-- Split input into SQL statements on semicolons at the end of a line. -/
def splitStatements (input : String) : List String :=
  let lines := input.splitOn "\n"
  let rec go : List String → String → List String
    | [], current =>
      let trimmed := stripTrailingWhitespace current
      if trimmed.isEmpty then [] else [trimmed]
    | line :: rest, current =>
      let combined := if current.isEmpty then line else current ++ "\n" ++ line
      let trimmed := stripTrailingWhitespace combined
      if trimmed.endsWith ";" then
        trimmed :: go rest ""
      else
        go rest combined
  go lines ""

/-- Run a session: process SQL statements from input against an optional
existing database at path. Write to the file on each COMMIT. Report results
as one JSON object per statement. -/
public def run (path : System.FilePath) (input : String) : IO UInt32 := do
  -- Open existing or start empty
  let snapshot ← openExisting path
  let initial : State := match snapshot with
    | some s => ⟨s, none⟩
    | none => .empty
  let statements := splitStatements input
  let mut state := initial
  let mut anyError := false
  for sql in statements do
    let trimmed := stripWhitespace sql
    if trimmed.isEmpty then continue
    match classifyStatement? trimmed with
    | none =>
      emitLine [("sql", trimmed), ("kind", "error"), ("detail", "unsupported statement")]
      anyError := true
    | some (.query q) =>
      try
        runSelect state q
      catch error =>
        emitLine [("sql", trimmed), ("kind", "error"), ("detail", toString error)]
        anyError := true
    | some (.write command _) =>
      let (nextState, wasError) ← runWrite state command trimmed
      state := nextState
      if wasError then anyError := true
      -- Persist on commit, or on autocommit edits (no active transaction)
      let shouldPersist := !wasError && match command with
        | .commit => true
        | .edit _ => state.pending.isNone  -- autocommit: edit committed directly
        | _ => false
      if shouldPersist then persist path state.committed
  return if anyError then 1 else 0

end SqliteSession
