module

import Lean.Data.Json
import Silmaril.Apps.Sqlar.Replay
import Silmaril.Formats.Sqlite.Sqlar.Native.Image

open Silmaril.Formats.Sqlite.Sqlar
open Silmaril.Apps.Sqlar
open Lean (Json toJson fromJson?)

private structure Header where
  name : String
  mode : Nat
  mtime : Int
  size : Int
  tag : String
  target : Option String
  raw : Nat
  packed : Nat
  deriving Lean.FromJson

private def readBytes (pipe : IO.FS.Handle) (size : Nat) : IO ByteArray := do
  let mut buf := ByteArray.empty
  while buf.size < size do
    let chunk ← pipe.read (size - buf.size).toUSize
    if chunk.isEmpty then throw (IO.userError "truncated payload")
    buf := buf ++ chunk
  return buf

private def snapshot (pipe : IO.FS.Handle) (disk compress : Bool) : IO Archive := do
  let mut rows := []
  repeat
    let line ← pipe.getLine
    if line.isEmpty then throw (IO.userError "incomplete snapshot")
    let j ← IO.ofExcept (Json.parse line)
    if j == Json.null then break
    let h : Header ← IO.ofExcept (fromJson? j)
    let raw ← readBytes pipe h.raw
    let packed ← readBytes pipe h.packed
    let (data, content) : Data × Content ← match h.tag, h.target with
      | "blob", none => pure (.blob packed, .file raw)
      | "text", some t => pure (.text t, .link t)
      | "null", none => pure (.null, .directory)
      | _, _ => throw (IO.userError "invalid snapshot tag")
    let m ← IO.ofExcept <| if disk then fromDisk h.name h.mode h.mtime content packed compress
      else admit ⟨h.name, h.mode, h.mtime, h.size, data⟩ content
    rows := m :: rows
  return rows.reverse

private def send (pipe : IO.FS.Handle) (j : Json) : IO Unit := do
  pipe.putStrLn j.compress
  pipe.flush

private def emit (p : Plan) : IO UInt32 := do
  let out ← IO.getStdout
  out.write (stdout p)
  out.flush
  return 0

private def execute (q : Request) (input : Input) : IO UInt32 := do
  unless input.sources.all relative do throw (IO.userError "unsafe source operand")
  let child ← IO.Process.spawn {
    cmd := "python3", args := #["-I", "-S", "-X", "utf8", "-c", include_str "adapter.py"],
    stdin := .piped, stdout := .piped }
  let exchange : IO (Option Plan) := do
    send child.stdin (toJson input)
    let a ← snapshot child.stdout false false
    let disk ← snapshot child.stdout true input.compress
    let p ← IO.ofExcept (plan q a disk)
    send child.stdin (effects p)
    if input.confirm then
      let seen ← snapshot child.stdout false false
      let reply := answer a p seen
      child.stdin.putStrLn reply
      child.stdin.flush
      if reply != "commit" then
        return none
    return some p
  let result ← try exchange
  catch err =>
    if (← child.tryWait).isNone then
      child.kill
      discard child.wait
    throw err
  -- After a flushed abort, let the helper close its uncommitted SQLite
  -- connection and exit. Only this wait reaps a completed exchange.
  let code ← child.wait
  let some p := result | throw (IO.userError "edit readback mismatch")
  if code != 0 then throw (IO.userError "effect interpreter failed")
  emit p

private def rejectSidecars (archive : String) : IO Unit := do
  for suffix in ["-journal", "-wal", "-shm"] do
    let sidecar := System.FilePath.mk (archive ++ suffix)
    try
      discard sidecar.symlinkMetadata
      throw (IO.userError "SQLite sidecar present")
    catch
      | .noFileOrDirectory .. => pure ()
      | e => throw e

/-- The caller owns a stable, clean main image. No SQL connection, subprocess
or effect interpreter is used on this path. -/
private def nativeList (q : Request) (archive : String) : IO UInt32 := do
  let path := System.FilePath.mk archive
  rejectSidecars archive
  let info ← path.symlinkMetadata
  unless info.type == .file && info.numLinks == 1 && info.byteSize.toNat ≤ Native.maxImage do
    throw (IO.userError "expected a bounded regular unaliased database")
  let bytes ← IO.FS.withFile path .read fun f => f.read (info.byteSize.toNat + 1).toUSize
  rejectSidecars archive
  unless bytes.size == info.byteSize.toNat do throw (IO.userError "snapshot size changed")
  let some a := Native.read? ⟨bytes⟩
    | throw (IO.userError "invalid or unsupported native SQLAR image")
  let p ← IO.ofExcept (plan q a [])
  emit p

public def main (argv : List String) : IO UInt32 := do
  try
    -- Lean's argv strings alone cannot certify the original POSIX byte encoding.
    unless (String.fromUTF8? (← IO.FS.readBinFile "/proc/self/cmdline")).isSome do
      throw (IO.userError "expected UTF-8 arguments")
    match parse argv with
    | .stop text code =>
      Silmaril.Cli.Host.io.emit text
      return code
    | .run c =>
      if c.native then nativeList c.q c.archive else execute c.q c.input
  catch err =>
    IO.eprintln s!"sqlar-lean: {err}"
    return 1
