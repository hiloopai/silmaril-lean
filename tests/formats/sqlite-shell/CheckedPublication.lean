module

import SqliteSession.PublicationIO
import Silmaril.Machine.SQLite.Session.Savepoint.Defs
meta import SqliteSession.PublicationIO
meta import Silmaril.Machine.SQLite.Session.Savepoint.Defs

open Silmaril.Machine.SQLite.Session
open Publication
open SqliteSession.PublicationIO
open System (FilePath)

-- Exercise the byte boundary only. No SQL or codec is involved.
private def image (n : Nat) (b : UInt8) : ByteArray := ⟨Array.replicate n b⟩

private def check (ok : Bool) (msg : String) : IO Unit :=
  unless ok do throw (IO.userError msg)

private def checkLog (log : IO.Ref (List Observation)) (expected : List Observation) : IO Unit := do
  check (decide ((← log.get).reverse = expected)) "wrong publication observations"

private def recordAt (path : FilePath) (log : IO.Ref (List Observation))
    (event : Observation) : IO Unit := do
  if let .ack .installed := event then
    let .attempt req :: _ ← log.get | throw (IO.userError "missing attempt")
    check ((← IO.FS.readBinFile path) == req.candidate) "acknowledged before installation"
  log.modify (event :: ·)

private def checkGate (path : FilePath) : IO Unit := do
  let log ← IO.mkRef []
  let (original, p) ← connect path (some (recordAt path log))
  check original.isNone "expected absent file"
  let bytes := image 1024 5
  let req := Observation.attempt ⟨path.toString, none, bytes⟩
  let s : Savepoint.State ByteArray := ⟨.empty, .named "m" (some bytes) (.begun none)⟩
  let persist := p.persistWith id
  let .ok _ ← (Savepoint.Plan.local s).publish persist | throw (IO.userError "local failed")
  checkLog log []
  check (!(← path.pathExists)) "local plan created a file"

  let stage := FilePath.mk (path.toString ++ ".sqlite-lean-stage")
  IO.FS.writeFile stage "occupied"
  let plan ← IO.ofExcept (s.control (.transaction .commit))
  let .error e ← plan.publish persist | throw (IO.userError "expected refusal")
  let refused := [req, Observation.ack (.refused e)]
  checkLog log refused
  check (!(← path.pathExists) && (← IO.FS.readFile stage) == "occupied") "collision changed files"
  IO.FS.removeFile stage
  let .ok next ← plan.publish persist | throw (IO.userError "retry failed")
  check (!next.active && next.committed == bytes) "wrong committed session"
  let created := refused ++ [req, .ack .installed]
  checkLog log created

  let small := image 512 9
  let .ok () ← legacyPersist p id small | throw (IO.userError "replacement failed")
  let replaced := created ++ [.attempt ⟨path.toString, some bytes, small⟩, .ack .installed]
  checkLog log replaced
  IO.FS.writeBinFile path bytes
  let .error stale ← persist bytes | throw (IO.userError "stale baseline accepted")
  checkLog log (replaced ++ [.attempt ⟨path.toString, some small, bytes⟩, .ack (.refused stale)])
  check ((← IO.FS.readBinFile path) == bytes) "stale refusal restored old baseline"

private def exception (action : IO Ack) : IO IO.Error := do
  try discard action
  catch e => return e
  throw (IO.userError "expected a terminal exception")

-- Run under strace with EIO injected into rename. Make no claim about
-- the target on this path. Catching the exception must not permit retry.
private def checkUnknown (path : FilePath) (cleanup : Bool) : IO Unit := do
  let old := image 512 1
  let bytes := image 512 2
  IO.FS.writeBinFile path old
  let log ← IO.mkRef []
  let (_, p) ← connect path (some (recordAt path log))
  let e ← exception (p.publish bytes)
  if cleanup then
    check ((toString e).contains "(staging cleanup failed:") "missing cleanup detail"
  else
    let .hardwareFault .. := e | throw e
  discard (exception (p.publish bytes))
  checkLog log [.attempt ⟨path.toString, some old, bytes⟩]

-- Inject ENOSYS on the first renameat2. Exercise the uninstrumented path.
private def checkCreation (path : FilePath) : IO Unit := do
  let bytes := image 512 4
  let (_, p) ← connect path
  let .error msg ← legacyPersist p id bytes | throw (IO.userError "expected refusal")
  check (msg.startsWith "publication failed: ") "missing publication diagnostic"
  check (!(← path.pathExists)) "creation silently fell back"
  let .installed ← p.publish bytes | throw (IO.userError "creation retry failed")
  check ((← IO.FS.readBinFile path) == bytes) "wrong image on retry"

-- Run as a user without permission to override file access checks.
private def checkReadOnly (path : FilePath) : IO Unit := do
  let bytes := image 512 3
  IO.FS.writeBinFile path bytes
  IO.setAccessRights path { user := { read := true } }
  let (original, p) ← connect path
  check (original == some bytes) "read-only open failed"
  let .refused _ ← p.publish (image 512 4) | throw (IO.userError "read-only install")
  check ((← IO.FS.readBinFile path) == bytes) "changed read-only target"

private def checkInstallThenThrow : IO Unit := do
  let probe ← Regression.installThenThrow
  check (probe.installed == some probe.candidate) "install-then-throw did not record installed bytes"
  check (!probe.firstReturned && !probe.ackReached) "install-then-throw produced an acknowledgment"
  check (probe.installCallsAfterFirst == 1) "install-then-throw retried inside one publication"
  check (!probe.secondReturned && probe.installCallsAfterSecond == 1)
    "terminal install-then-throw connection allowed retry"

private def checkObserverFailure (path : FilePath) : IO Unit := do
  let bytes := image 512 3
  let ackReached ← IO.mkRef false
  let installReads ← IO.mkRef ([] : List ByteArray)
  let (_, p) ← connect path (some fun
    | .attempt _ => pure ()
    | .ack _ => do
        ackReached.set true
        installReads.modify ((← IO.FS.readBinFile path) :: ·)
        throw (IO.userError "observer failed"))
  let e ← exception (p.publish bytes)
  check (toString e == "observer failed") "observer failure swallowed"
  check ((← ackReached.get) && (← installReads.get) == [bytes])
    "observer failure did not record the installed bytes and reached ack"
  check ((← IO.FS.readBinFile path) == bytes) "installation lost"
  let retry ← exception (p.publish bytes)
  check (toString retry == "publication connection unavailable")
    "observer failure allowed retry after terminal exception"
  check ((← IO.FS.readBinFile path) == bytes && (← installReads.get) == [bytes])
    "observer failure retried or changed the installed image"

public def main (args : List String) : IO Unit := IO.FS.withTempDir fun d => do
  match args with
  | [] =>
    checkGate (d / "db")
    checkInstallThenThrow
    checkObserverFailure (d / "other")
  | ["--readonly"] => checkReadOnly (d / "db")
  | ["--enosys"] => checkCreation (d / "db")
  | ["--eio"] => checkUnknown (d / "db") false
  | ["--cleanup"] => checkUnknown (d / "db") true
  | _ => throw (IO.userError "expected no arguments, --readonly, --enosys, --eio or --cleanup")
  IO.println "Checked publication passed."
