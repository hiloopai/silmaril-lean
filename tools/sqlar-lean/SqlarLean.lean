module

import Lean.Data.Json
import Silmaril.Cli.Spec.Sqlar.Defs
import Silmaril.Formats.Sqlite.Sqlar.Native.Image

open Silmaril.Formats.Sqlite.Sqlar
open Lean (Json toJson fromJson?)

private structure Input where
  archive : String
  root : String
  adds : Bool
  edit : Bool
  sources : List String
  compress : Bool
  deriving Lean.ToJson

private def arguments (shell : Bool) (m : Silmaril.Cli.Matches) :
    Except String (Request × Input) := do
  let modes : List (String × Op) := [
    ("create", .create), ("insert", .insert), ("update", .update),
    ("list", .list), ("extract", .extract), ("delete", .remove), ("remove", .remove)]
  let op ← match modes.filter fun pair => m.flag pair.1 with
    | [(_, op)] => pure op
    | [] => if shell then throw "operation required" else pure Op.insert
    | _ => throw "conflicting operations"
  let some archive := m.str? (if shell then "file" else "archive") | throw "archive required"
  let root := (m.str? "directory").getD "."
  if archive.isEmpty || root.isEmpty then throw "empty archive or directory path"
  let names := (m.strs "names").map fun s =>
    if shell && !op.adds then (s.dropEndWhile (· == '/')).toString else s
  if names.isEmpty && (op == .remove || (op.adds && op != .create)) then
    throw "member operand required"
  if (m.flag "native" && op != .list) || (m.flag "no-compress" && !op.adds) || (m.flag "glob" && op.adds) ||
      ((m.str? "directory").isSome && !op.adds && op != .extract) then
    throw "option does not apply to this operation"
  let dryrun := m.flag "dryrun"
  let request : Request := ⟨op, shell, names, !shell || m.flag "glob", m.flag "verbose", dryrun⟩
  let edit := !dryrun && (op.adds || op == .remove)
  return (request, ⟨archive, root, op.adds, edit, if op.adds then names else [],
    !m.flag "no-compress"⟩)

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

private def effects (p : Plan) : Json :=
  let puts := p.edit.put.map fun m => (m.name, usePacked m)
  Json.mkObj [("erase", toJson p.edit.erase), ("put", toJson puts),
    ("write", toJson (p.write.map Member.name))]

private def send (pipe : IO.FS.Handle) (j : Json) : IO Unit := do
  pipe.putStrLn j.compress
  pipe.flush

private def execute (q : Request) (input : Input) : IO UInt32 := do
  unless input.sources.all relative do throw (IO.userError "unsafe source operand")
  let child ← IO.Process.spawn {
    cmd := "python3", args := #["-I", "-S", "-X", "utf8", "-c", include_str "adapter.py"],
    stdin := .piped, stdout := .piped }
  let p ← try
    send child.stdin (toJson input)
    let a ← snapshot child.stdout false false
    let disk ← snapshot child.stdout true input.compress
    let p ← IO.ofExcept (plan q a disk)
    send child.stdin (effects p)
    pure p
  catch err =>
    if (← child.tryWait).isNone then
      child.kill
      discard child.wait
    throw err
  if (← child.wait) != 0 then throw (IO.userError "effect interpreter failed")
  for line in p.lines do IO.println line
  return 0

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
  for line in p.lines do IO.println line
  return 0

private def run (shell : Bool) (m : Silmaril.Cli.Matches) : IO UInt32 := do
  match arguments shell m with
  | .error msg =>
    IO.eprintln ("sqlar-lean: " ++ msg)
    return 2
  | .ok (q, input) =>
    if m.flag "native" then nativeList q input.archive else execute q input

public def main (argv : List String) : IO UInt32 := do
  try
    -- Lean's argv strings alone cannot certify the original POSIX byte encoding.
    unless (String.fromUTF8? (← IO.FS.readBinFile "/proc/self/cmdline")).isSome do
      throw (IO.userError "expected UTF-8 arguments")
    match argv with
    | "ar" :: args => Silmaril.Cli.Spec.Sqlar.shell.main (run true) (Silmaril.Cli.Spec.Sqlar.normalize args)
    | args => Silmaril.Cli.Spec.Sqlar.standalone.main (run false) args
  catch err =>
    IO.eprintln s!"sqlar-lean: {err}"
    return 1
