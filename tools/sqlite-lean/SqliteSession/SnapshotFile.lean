module

/-! Linux file boundary for a single, exclusively owned packed database.
The caller supplies a stable, trusted directory. Path checks and the rename
are separate operations. This is neither a lock nor crash recovery. -/

namespace SqliteSession.SnapshotFile

open System (FilePath)

private def sidecars := ["-journal", "-wal", "-shm"]
private def staging := ".sqlite-lean-stage"

-- lstat sees dangling links. Permission errors must never mean "absent".
private def inspect (path : FilePath) : IO (Option IO.FS.Metadata) := do
  try return some (← path.symlinkMetadata)
  catch e =>
    match e with
    | .noFileOrDirectory .. => return none
    | _ => throw e

private def checkPath (path : FilePath) : IO Unit := do
  unless System.Platform.isLinux do throw (IO.userError "file sessions require Linux")
  let parts := path.toString.splitOn "/"
  if path.fileName.isNone || parts.contains ".." || path.toString.contains ':' ||
      path.toString.contains '\x00' || (staging :: sidecars).any (path.toString.endsWith ·) then
    throw (IO.userError "unsafe database path")
  let mut parent : FilePath := if path.isAbsolute then "/" else "."
  for part in parts.dropLast do
    unless part.isEmpty || part == "." do
      parent := parent / part
      unless (← parent.symlinkMetadata).type == .dir do
        throw (IO.userError "expected a directory without symbolic links")

private def checkSidecars (path : FilePath) : IO Unit := do
  for suffix in sidecars do
    if (← inspect ⟨path.toString ++ suffix⟩).isSome then
      throw (IO.userError "SQLite sidecar present")

private structure Image where
  bytes : ByteArray
  modified : IO.FS.SystemTime
  deriving BEq

-- Page 1 has 404 bytes for cells and pointers, at least six per table.
private def readImage (path : FilePath) (writable := false) : IO (Option Image) := do
  let some m ← inspect path | return none
  unless m.type == .file && m.numLinks == 1 do
    throw (IO.userError "expected a regular database file with one link")
  let n := m.byteSize.toNat
  unless n ≥ 512 && n ≤ (1 + 404 / 6) * 512 && n % 512 == 0 do
    throw (IO.userError "unsupported packed database size")
  -- O_RDWR checks write access without truncation before replacing a file.
  let bytes ← IO.FS.withFile path (if writable then .readWrite else .read) fun h =>
    h.read (n + 1).toUSize
  let after ← path.symlinkMetadata
  unless bytes.size == n && after.type == .file && after.numLinks == 1 &&
      after.byteSize == m.byteSize && after.modified == m.modified do
    throw (IO.userError "database changed during read")
  return some ⟨bytes, m.modified⟩

private def load (path : FilePath) (writable := false) : IO (Option Image) := do
  checkPath path
  checkSidecars path
  let image ← readImage path writable
  checkSidecars path
  return image

private def replace (path : FilePath) (expected : Option Image) (bytes : ByteArray) :
    IO Image := do
  checkPath path
  let tmp : FilePath := ⟨path.toString ++ staging⟩
  -- Only remove a staging file we successfully created ourselves.
  let h ← IO.FS.Handle.mk tmp .writeNew
  try
    IO.setAccessRights tmp { user := { read := true, write := true } }
    h.write bytes
    h.flush
    let some staged ← readImage tmp | throw (IO.userError "missing staged image")
    unless staged.bytes == bytes do throw (IO.userError "staged image readback mismatch")
    unless (← load path expected.isSome) == expected do
      throw (IO.userError "database changed since last snapshot")
    if expected.isNone then IO.FS.renameIfNew tmp path else IO.FS.rename tmp path
    return staged
  catch e =>
    try IO.FS.removeFile tmp
    catch cleanup =>
      throw (IO.userError s!"{e} (staging cleanup failed: {cleanup})")
    throw e

/-- Open after checking script framing. Only a successful rename advances the
baseline, which tracks exact bytes and mtime independently of savepoints. -/
public def connect (path : FilePath) : IO (Option ByteArray × (ByteArray → IO Unit)) := do
  let original ← load path
  let last ← IO.mkRef original
  let publish := fun bytes => do
    let staged ← replace path (← last.get) bytes
    last.set (some staged)
  return (original.map Image.bytes, publish)

end SqliteSession.SnapshotFile
