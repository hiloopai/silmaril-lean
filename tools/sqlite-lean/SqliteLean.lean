module

import Lean.Data.Json
import Silmaril.Cli.Spec.LeanSqliteShell.Defs
import Silmaril.Formats.Sqlite.Shell.Defs
import Silmaril.Formats.Sqlite.BTree.Rowid.Defs
import SqliteCreate
import SqliteCreate.Session
import SqliteCreate.Session.ImmutableSnapshot

open Silmaril.Formats.Sqlite
open Silmaril.Formats.Sqlite.BTree.Rowid
open Silmaril.Cli.Spec.LeanSqliteShell

private def rejectSidecars (path : System.FilePath) : IO Unit := do
  for suffix in ["-journal", "-wal", "-shm"] do
    if ← (System.FilePath.mk (path.toString ++ suffix)).pathExists then
      throw (IO.userError "SQLite sidecar present; expected a clean immutable snapshot")

private def snapshot (path : System.FilePath) : IO Silmaril.Formats.Bytes := do
  let canonical ← IO.FS.realPath path
  rejectSidecars path
  rejectSidecars canonical
  let metadata ← canonical.metadata
  unless metadata.type == .file && metadata.byteSize == 1024 do
    throw (IO.userError "expected a regular 1024-byte snapshot")
  let bytes ← IO.FS.withFile canonical .read fun file => file.read 1025
  rejectSidecars path
  rejectSidecars canonical
  unless bytes.size == 1024 do throw (IO.userError "snapshot size changed")
  pure ⟨bytes⟩

private def openTable (path : System.FilePath) : IO Vdbe.Table := do
  let bytes ← snapshot path
  let some table := TableLeaf.open? bytes | throw (IO.userError "malformed or unsupported SQLite image")
  pure table

private def select (path : System.FilePath) (sql : String) : IO Unit := do
  let some query := Shell.parse? sql | throw (IO.userError "unsupported SELECT")
  let table ← openTable path
  let result ← IO.ofExcept (Shell.execute table query)
  IO.println (Lean.Json.mkObj [
    ("columns", Lean.toJson result.columns), ("rows", Lean.toJson result.rows)]).compress

private def immutableBytes (path : System.FilePath) : IO Silmaril.Formats.Bytes := do
  let canonical ← IO.FS.realPath path
  rejectSidecars path
  rejectSidecars canonical
  let metadata ← canonical.metadata
  unless metadata.type == .file do
    throw (IO.userError "expected a regular SQLite database image")
  let bytes : Silmaril.Formats.Bytes := ⟨← IO.FS.readBinFile canonical⟩
  rejectSidecars path
  rejectSidecars canonical
  let some image := File.parse? bytes | throw (IO.userError "malformed or unsupported SQLite image")
  unless image.header.pageCountValid do
    throw (IO.userError "database header is not a clean immutable snapshot")
  unless image.header.writeVersion == 1 && image.header.readVersion == 1 do
    throw (IO.userError "WAL-mode or recovery format SQLite images are unsupported")
  pure bytes

private def immutable (path : System.FilePath) (sql : Option String) : IO Unit := do
  let input ← match sql with
    | some text => pure text
    | none => (← IO.getStdin).readToEnd
  let batch ← IO.ofExcept (SqliteSession.frames input)
  let bytes ← immutableBytes path
  let snapshot ← IO.ofExcept (SqliteSession.ImmutableSnapshot.ofBytes bytes
    (fun img root => openCursor img root) Cursor.next)
  let mut failed := false
  for frame in batch do
    match frame.parseSession with
    | .ok (.inl _) =>
      failed := true
      SqliteSession.reportError frame.sql "immutable reader rejects transaction/control statements"
    | .ok (.inr stmt) =>
      match snapshot.query stmt with
      | .ok result => SqliteSession.reportResult frame.sql result
      | .error message =>
        failed := true
        SqliteSession.reportError frame.sql message
    | .error message =>
      failed := true
      SqliteSession.reportError frame.sql message
  if failed then throw (IO.userError "immutable read completed with errors")

private def runRequest : Request → IO Unit
  | .query database sql => do
    let sql ← match sql with
      | some text => pure text
      | none => (← IO.getStdin).readToEnd
    select (System.FilePath.mk database) sql
  | .schema database => do
    let _ ← openTable (System.FilePath.mk database)
    IO.println (IntTable.schemaSql ++ ";")
  | .create path values => SqliteCli.create (System.FilePath.mk path) values
  | .session database => SqliteSession.run database
  | .immutable database sql => immutable (System.FilePath.mk database) sql

private def run (matched : Silmaril.Cli.Matches) : IO UInt32 := do
  let some request := Request.ofMatches matched | do
    IO.eprintln "sqlite_lean: invalid command arguments"
    return 2
  runRequest request
  return 0

private def runReported (matched : Silmaril.Cli.Matches) : IO UInt32 := do
  try run matched
  catch error =>
    IO.eprintln s!"sqlite_lean: {error}"
    return 1

public def main (args : List String) : IO UInt32 :=
  let normalized := normalize args
  -- Legacy requests retain the Lean runtime's exception diagnostics.
  command.main (if normalized == args then runReported else run) normalized
