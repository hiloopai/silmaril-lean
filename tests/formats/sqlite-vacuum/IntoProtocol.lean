module

import Silmaril.Machine.SQLite.Session.VacuumInto.Thms
import Silmaril.Machine.SQLite.Session.Publication.Model.Thms
meta import Silmaril.Machine.SQLite.Session.VacuumInto.Defs
meta import Silmaril.Machine.SQLite.Session.Publication.Model.Defs

open Silmaril.Formats Silmaril.Formats.Sqlite
open Silmaril.Machine.SQLite.Session.Publication
open Silmaril.Machine.SQLite.Session.VacuumInto

private def limits : BTree.Wire.Tree.Limits := ⟨64, 4, 1024, 4⟩

/-- Use only the pure session model. Its observation log supplies the
attempt and acknowledgment independently of the receipt checker. -/
private def receipt (file : String) (w : Model.World) (bytes : ByteArray) : IO (Receipt String) := do
  let (_, after) := (Model.publisher.publish bytes).run w
  let [.attempt sent, .ack reply] := after.log | throw (IO.userError "model log")
  return ⟨file, sent, reply, w.target.map (·.bytes), after.target.map (·.bytes),
    after.baseline.map (·.bytes)⟩

private def check (folder : System.FilePath) (row : String) : IO Unit := do
  let [kind, src, dst, links, origin, lock, size] := row.splitOn " "
    | throw (IO.userError "bad observation")
  let q : Call String :=
    ⟨src, ⟨some "out", .incremental, {pageSize? := some 1024}⟩, kind != "transaction", .sqlite⟩
  if kind == "transaction" then
    let .error .statement := preflight q | throw (IO.userError "transaction")
    return
  let .ok eligible := preflight q | throw (IO.userError "preflight")
  let some count := links.toNat? | throw (IO.userError "links")
  let d : Opened String := ⟨"out", dst, if origin == "absent" then none else some (dst, 0), 0, count⟩
  let .ok pending := checkOpen eligible.down d | throw (IO.userError "open")
  if lock == "busy" then
    let some n := size.toNat? | throw (IO.userError "size")
    let .error (.sourceBusy opened (.present file 0)) := admit pending.down (.busy (.present dst n))
      | throw (IO.userError "lost residue")
    unless file == dst && opened.prior == d.prior do throw (IO.userError "residue identity")
    return
  unless lock == "shared" do throw (IO.userError "grant")
  let source := Bytes.mk (← IO.FS.readBinFile (folder / kind / "src"))
  let stock := Bytes.mk (← IO.FS.readBinFile (folder / kind / "out"))
  let .ok a := admit pending.down (.granted src source) | throw (IO.userError "admit")
  let .ok c := prepare a limits | throw (IO.userError "prepare")
  let .ok _ := Vacuum.Detached.replay c.before stock q.request | throw (IO.userError "stock replay")
  let w := Model.World.connected "out" (some ⟨ByteArray.empty, 1⟩)
  let r ← receipt dst w c.bytes.data
  let .ok _ := finish a c (some r) | throw (IO.userError "valid installation")
  if kind == "linked" then
    let .ok strict := preflight { q with links := .single } | throw (IO.userError "strict preflight")
    let .error (.destination _) := checkOpen strict.down d | throw (IO.userError "link policy")
  if kind != "absent" then return

  for bad in [{ d with file := src }, { d with path := "elsewhere" }, { d with size := 1 },
      { d with prior := some (src, 0) }, { d with prior := some (dst, 1) }] do
    let .error (.destination _) := checkOpen eligible.down bad | throw (IO.userError "destination")
  let .error (.sourceMismatch _) := admit pending.down (.granted dst source)
    | throw (IO.userError "substituted source")
  let wrong := { q with request := { q.request with mode := .off } }
  let .ok e := preflight wrong | throw (IO.userError "wrong mode preflight")
  let .ok o := checkOpen e.down d | throw (IO.userError "wrong mode open")
  let .ok b := admit o.down (.granted src source) | throw (IO.userError "wrong mode grant")
  let .error (.preparation (.input .profile) (.present _ 0)) := prepare b limits
    | throw (IO.userError "wrong mode")
  let denied ← receipt dst { w with faults := [some ⟨"refused"⟩] } c.bytes.data
  let .error (.publicationRefused _ (.present _ 0)) := finish a c (some denied)
    | throw (IO.userError "inner refusal")
  let stale ← receipt dst { w with target := some ⟨ByteArray.empty, 2⟩ } c.bytes.data
  let .error (.publicationRefused _ (.present _ 0)) := finish a c (some stale)
    | throw (IO.userError "stale empty baseline")
  let alternate ← receipt dst w stock.data
  for bad in [none, some alternate, some { r with file := src }, some { r with entry := none },
      some { r with after := some stock.data }, some { r with nextBaseline := none },
      some { r with sent := { r.sent with path := "src" } }, some { denied with after := none }] do
    let .error .unconfirmed := finish a c bad | throw (IO.userError "invalid receipt")

public def main (args : List String) : IO Unit := do
  let [root] := args | throw (IO.userError "expected trace fixture directory")
  let dir := System.FilePath.mk root
  for row in ← IO.FS.lines (dir / "events") do check dir row
  IO.println "detached admission, BUSY residue, model installation and refusal controls passed"
