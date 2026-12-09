module

public import Silmaril.Machine.SQLite.Session.Publication.Defs
import SqliteSession.SnapshotFile

/-! # Checked publication through SnapshotFile

One serial caller with exclusive access in a trusted, stable local Linux
directory. SnapshotFile compares source bytes and mtime, then renames.
Another writer could change the source between those calls. Only creation
uses RENAME_NOREPLACE. There is no lock, compare-and-swap, fsync or crash
recovery. Host outcomes are trusted and no filesystem law is proved here.
-/

namespace SqliteSession.PublicationIO

open Silmaril.Machine.SQLite.Session.Publication

-- SnapshotFile exposes IO.Error, including untagged guard and cleanup errors.
-- Accept only definite rejections under the above local filesystem assumptions.
-- Match specific guards exactly so a changed or compound diagnostic escapes.
private def definite : IO.Error → Bool
  | .alreadyExists _ code _ => code == 17 -- Linux EEXIST
  | .permissionDenied _ code _ => code == 1 || code == 13 || code == 30 -- EPERM, EACCES, EROFS
  | .unsupportedOperation code _ => code == 38 -- ENOSYS on Linux x86-64
  | .userError msg =>
    msg == "database changed since last snapshot" || msg == "SQLite sidecar present"
  | _ => false

private def backend (install : ByteArray → IO Unit) : Publisher IO where
  publish bytes := do
    try
      install bytes
      return .installed
    catch e =>
      if definite e then return .refused ⟨toString e⟩
      throw e

/-- Open once. Instrumentation is optional. The outer option tracks whether
the connection may be used again. An escaping exception leaves it unusable,
even if the caller catches the exception. In particular EIO, interruption
and unclassified cleanup failures do not produce an acknowledgment.

The observer must leave the target alone. Its exceptions propagate outside
the install handler. An exception after installation cannot undo it. -/
public def connect (path : System.FilePath) (observe : Option (Observation → IO Unit) := none) :
    IO (Option ByteArray × Publisher IO) := do
  let (original, install) ← SnapshotFile.connect path
  let ready ← IO.mkRef (some original)
  let raw := backend install
  let publish := fun bytes => do
    let some baseline ← ready.get | throw (IO.userError "publication connection unavailable")
    ready.set none
    let reply ← match observe with
      | none => raw.publish bytes
      | some record => (raw.observed (pure (path.toString, baseline)) record).publish bytes
    ready.set (some (match reply with | .installed => some bytes | .refused _ => baseline))
    return reply
  return (original, ⟨publish⟩)

/-- Compatibility with a string-error gate. Escaping IO errors remain terminal. -/
public def legacyPersist {σ : Type} (p : Publisher IO) (bytesOf : σ → ByteArray)
    (snapshot : σ) : IO (Except String Unit) := do
  return (← p.persistWith bytesOf snapshot).mapError NotPublished.diagnostic

end SqliteSession.PublicationIO
