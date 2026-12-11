module

import Silmaril.Formats.Sqlite.Vacuum.Defs
import Silmaril.Formats.Sqlite.Vacuum.WalSnapshot
import SqliteCreate.Session.Input

open Silmaril.Formats
open Silmaril.Formats.Sqlite

private def usage : String :=
  "sqlite_vacuum_lean into [--allow-empty-existing] [--page-size N] [--reserve N] SOURCE DEST\n" ++
  "sqlite_vacuum_lean into-wal LOG [INTO options] BASE DEST    # detached copies only\n" ++
  "sqlite_vacuum_lean sql MAIN [--attach NAME PATH] [--bind TEXT] SQL\n" ++
  "sqlite_vacuum_lean check SOURCE\n" ++
  "sqlite_vacuum_lean in-place SOURCE    # unsupported in this deliverable; refuses\n\n" ++
  "Native Lean VACUUM INTO slice. INTO creates DEST from SOURCE without mutating SOURCE.\n" ++
  "Existing non-empty destinations are refused. For into, empty destinations require\n" ++
  "--allow-empty-existing. URI filenames, live connections, WAL/sidecars,\n" ++
  "auto_vacuum and extension execution are not\n" ++
  "implemented. Table and index trees support overflow.\n"

private def rejectSidecars (path : System.FilePath) : IO Unit := do
  for suffix in ["-journal", "-wal", "-shm"] do
    if ← (System.FilePath.mk (path.toString ++ suffix)).pathExists then
      throw (IO.userError s!"SQLite sidecar present next to {path}; expected a clean immutable snapshot")

private def rejectUri (text : String) : IO Unit := do
  if text.startsWith "file:" then
    throw (IO.userError "URI filenames are not admitted by sqlite_vacuum_lean")

private def readSource (path : System.FilePath) : IO Bytes := do
  rejectUri path.toString
  let canonical ← IO.FS.realPath path
  rejectSidecars path
  rejectSidecars canonical
  let metadata ← canonical.metadata
  unless metadata.type == .file do
    throw (IO.userError s!"source is not a regular file: {canonical}")
  let bytes ← IO.FS.readBinFile canonical
  rejectSidecars path
  rejectSidecars canonical
  pure ⟨bytes⟩

private def sameExistingFile (source dest : System.FilePath) : IO Bool := do
  if ← dest.pathExists then
    return (← IO.FS.realPath source) == (← IO.FS.realPath dest)
  else
    return false

private def admitDestination (source dest : System.FilePath) (allowEmptyExisting : Bool) : IO Unit := do
  rejectUri dest.toString
  rejectSidecars dest
  -- Keep the source and its sidecar namespace untouched, including through
  -- aliases of the containing directory.
  let canonical ← IO.FS.realPath source
  let dir ← IO.FS.realPath (dest.parent.getD ".")
  let target := dir / dest.fileName.getD ""
  for suffix in ["-journal", "-wal", "-shm"] do
    if target.toString == canonical.toString ++ suffix then
      throw (IO.userError "destination would create a source sidecar")
  if ← sameExistingFile source dest then
    throw (IO.userError "destination aliases source")
  if ← dest.pathExists then
    let canonical ← IO.FS.realPath dest
    let metadata ← dest.symlinkMetadata
    unless metadata.type == .file && metadata.numLinks == 1 do
      throw (IO.userError s!"destination exists and is not a regular one-link file: {canonical}")
    if metadata.byteSize == 0 then
      unless allowEmptyExisting do
        throw (IO.userError "destination exists as an empty file; pass --allow-empty-existing to use SQLite's admitted empty-existing case")
    else
      throw (IO.userError "destination exists and is non-empty; refusing to overwrite")

private def writeDestination (dest : System.FilePath) (bytes : Bytes) (allowEmptyExisting : Bool) : IO Unit := do
  if ← dest.pathExists then
    unless allowEmptyExisting do
      throw (IO.userError "destination appeared before create; refusing to overwrite")
    IO.FS.withFile dest .readWrite fun handle => do
      unless (← handle.read 1).size == 0 do
        throw (IO.userError "destination is no longer empty")
      handle.write bytes.data
      handle.flush
  else
    IO.FS.withFile dest .writeNew fun handle => do
      handle.write bytes.data
      handle.flush

private def parseInto (opt : Vacuum.Options) (allow : Bool) :
    List String → Option (Vacuum.Options × Bool × String × String)
  | "--allow-empty-existing" :: rest => parseInto opt true rest
  | "--page-size" :: n :: rest => do
      let size ← n.toNat?
      parseInto { opt with pageSize? := some size } allow rest
  | "--reserve" :: n :: rest => do
      let reserve ← n.toNat?
      parseInto { opt with reserve? := some reserve } allow rest
  | [src, dest] => some (opt, allow, src, dest)
  | _ => none

private def runIntoFiles (opt : Vacuum.Options) (allowEmptyExisting : Bool)
    (sourceText destText : String) (log? : Option System.FilePath := none) : IO UInt32 := do
  let source := System.FilePath.mk sourceText
  let dest := System.FilePath.mk destText
  let base ← readSource source
  let input ← match log? with
    | none => pure base
    | some log => do
        admitDestination log dest allowEmptyExisting
        let wal ← readSource log
        match Vacuum.walSource base wal with
        | .ok bytes => pure bytes
        | .error error => throw (IO.userError error.message)
  admitDestination source dest allowEmptyExisting
  let result ← match Vacuum.compactInto input opt with
    | .ok result => pure result
    | .error error => throw (IO.userError error.message)
  admitDestination source dest allowEmptyExisting
  if let some log := log? then admitDestination log dest allowEmptyExisting
  writeDestination dest result.bytes allowEmptyExisting
  IO.println s!"vacuum-into ok: {source} -> {dest} ({result.bytes.length} bytes)"
  return 0

private def runInto (args : List String) (log? : Option System.FilePath := none) : IO UInt32 := do
  match parseInto {} false args with
  | some (opt, allowEmptyExisting, sourceText, destText) =>
      runIntoFiles opt allowEmptyExisting sourceText destText log?
  | _ =>
      IO.eprintln usage
      return 2

private def runCheck : List String → IO UInt32
  | [sourceText] => do
      let input ← readSource (System.FilePath.mk sourceText)
      match Vacuum.decodeSupported input with
      | .ok db =>
          IO.println s!"supported: pages={db.image.pageCount} page_size={db.image.header.pageSize} objects={db.objects.length}"
          return 0
      | .error error =>
          IO.eprintln s!"sqlite_vacuum_lean: {error.message}"
          return 1
  | _ => do
      IO.eprintln usage
      return 2

private def runInPlace : List String → IO UInt32
  | [_sourceText] => do
      IO.eprintln "sqlite_vacuum_lean: in-place VACUUM is unsupported in this deliverable; use INTO"
      return 1
  | _ => do
      IO.eprintln usage
      return 2

namespace SnapshotSQL

open Std.Internal.Parsec Std.Internal.Parsec.String
open SqliteSession.Lex

private inductive Part where
  | literal (text : String)
  | parameter

private def part : Parser Part :=
  (Part.literal <$> quoted '\'') <|>
  (skipChar '?' *> symbol '1' *> pure Part.parameter)

private def filename : Parser (List Part) := do
  let first ← part
  let rest ← many (skipChar '|' *> symbol '|' *> part)
  return first :: rest.toList

/-- Resolve the entire frame before touching a file. INTO is optional
in the grammar so that plain VACUUM and temp have separate outcomes. -/
private def statement : Parser (String × Option (List Part)) := do
  spaces
  kw "vacuum"
  if ← accept "into" then
    return ("main", some (← filename))
  let schema ← (SqliteSession.Identifier.savepoint <|> pure "main")
  let into? ← if ← accept "into" then some <$> filename else pure none
  return (schema.toLower, into?)

private structure Environment where
  schemas : List (String × String)
  bind? : Option String := none

private def arguments (env : Environment) : List String → Except String (Environment × String)
  | "--attach" :: name :: path :: tail => do
      let name := name.toLower
      if name.isEmpty || name == "temp" || env.schemas.any (·.1 == name) then
        throw "invalid or duplicate attached schema name"
      if env.schemas.length > 10 then throw "too many attached databases"
      arguments { env with schemas := (name, path) :: env.schemas } tail
  | "--bind" :: text :: tail =>
      arguments { env with bind? := some text } tail
  | [sql] => pure (env, sql)
  | _ => throw usage

private def pathOnly (name : String) : IO Unit := do
  rejectUri name
  if name.isEmpty || name == ":memory:" then
    throw (IO.userError "only persistent snapshot paths are supported")

def execute (mainPath : String) (args : List String) : IO UInt32 := do
  let (env, sql) ← IO.ofExcept (arguments { schemas := [("main", mainPath)] } args)
  let frames ← IO.ofExcept (SqliteSession.frames sql)
  let [frame] := frames.toList | throw (IO.userError "expected exactly one VACUUM statement")
  let (name, into?) ← IO.ofExcept ((statement <* eof).run frame.body)
  for (_, path) in env.schemas do
    pathOnly path
    unless (← (System.FilePath.mk path).metadata).type == .file do
      throw (IO.userError "expected regular snapshot files")
  -- The compiler emits no OP_Vacuum for temp, even with an unbound parameter.
  if name == "temp" then return 0
  let some (_, path) := env.schemas.find? (·.1 == name)
    | throw (IO.userError s!"unknown database {name}")
  let some parts := into? | return ← runInPlace [path]
  let mut dest := ""
  for p in parts do
    match p with
    | .literal s => dest := dest ++ s
    | .parameter =>
        let some value := env.bind? | throw (IO.userError "non-text filename")
        dest := dest ++ value
  pathOnly dest
  -- SQLite needs one more ATTACH slot for the rebuild database.
  if env.schemas.length > 10 then throw (IO.userError "too many attached databases")
  -- Even an empty unselected snapshot is never an output file.
  for (_, src) in env.schemas do
    admitDestination src dest true
  runIntoFiles {} true path dest

end SnapshotSQL

private def run : List String → IO UInt32
  | "into-wal" :: log :: args => runInto args (some (System.FilePath.mk log))
  | "sql" :: path :: args => SnapshotSQL.execute path args
  | "into" :: args => runInto args
  | "check" :: args => runCheck args
  | "in-place" :: args => runInPlace args
  | _ => do
      IO.eprintln usage
      return 2

public def main (args : List String) : IO UInt32 := do
  try run args
  catch error =>
    IO.eprintln s!"sqlite_vacuum_lean: {error}"
    return 1
