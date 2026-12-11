module

import Silmaril.Formats.Sqlite.Schema.Clustered.Defs
import Silmaril.Formats.Sqlite.Integrity.Resolved.Defs
meta import Silmaril.Formats.Sqlite.Schema.Clustered.Defs
meta import Silmaril.Formats.Sqlite.Integrity.Resolved.Defs

open Silmaril.Formats Silmaril.Formats.Sqlite
open Schema.Clustered

private def limits : BTree.Wire.Tree.Limits := ⟨8, 2, 1024, 1⟩
private def file (dir : System.FilePath) (name : String) : IO Bytes := do
  return ⟨← IO.FS.readBinFile (dir / name)⟩

private def expected : List Row := [⟨1, some 33, -3⟩, ⟨5, some 22, -3⟩, ⟨-2, some 11, 7⟩]

public def main (args : List String) : IO Unit := do
  let [folder] := args | throw (IO.userError "expected scratch directory")
  let dir := System.FilePath.mk folder
  let mut original := []
  for name in ["source", "place", "mapped", "bounds", "reverse", "duplicate", "separated", "null-key"] do
    let s ← IO.ofExcept ((Integrity.WholeImage.read (← file dir name) limits).mapError reprStr)
    let b ← IO.ofExcept ((Schema.Clustered.bind s).mapError reprStr)
    let root := if name == "mapped" then 3 else 2
    let .error (.declaration n) := Integrity.Resolved.bind s []
      | throw (IO.userError "changed resolver gate")
    unless n == root && b.tree.assembly.root == root && b.root.toInt == (root : Nat) do
      throw (IO.userError "wrong binding root")
    if name == "null-key" then
      unless b.rows?.isNone do throw (IO.userError "projected NULL key")
      continue
    let some rows := b.rows? | throw (IO.userError s!"lost projection on {name}")
    let ordered := decide (OrderedKeys rows)
    let unique := decide (UniqueKeys rows)
    let records := b.tree.assembly.entries
    if name == "source" then original := records
    match name with
    | "reverse" =>
      unless !ordered && unique && decide (records.Perm original) do
        throw (IO.userError "lost out-of-order records")
    | "duplicate" | "separated" =>
      unless !unique && ordered == (name == "duplicate") && decide (rows.Nodup) do
        throw (IO.userError "confused key and payload")
    | "bounds" =>
      unless ordered && unique && b.names.a == "x" &&
          rows == [⟨-9223372036854775808, none, 0⟩, ⟨9223372036854775807, some 0, 0⟩] do
        throw (IO.userError "signed key or nullable tail")
    | _ =>
      unless ordered && unique && rows == expected && records == original do
        throw (IO.userError "unexpected clustered rows")
  for (name, reason) in [("key-order", Refusal.declaration), ("type", .declaration),
      ("owner", .declaration), ("family", .family), ("rowid", .catalog), ("secondary", .catalog)] do
    let s ← IO.ofExcept ((Integrity.WholeImage.read (← file dir name) limits).mapError reprStr)
    let .error why := Schema.Clustered.bind s | throw (IO.userError s!"bound {name}")
    unless why == reason do throw (IO.userError s!"wrong refusal on {name}")
  let .error (.tree 3 _) := Integrity.WholeImage.read (← file dir "root") limits
    | throw (IO.userError "out-of-file root passed physical read")
  unless (restore? [.integer 1, .integer 2, .integer 3, .integer 4]).isNone do
    throw (IO.userError "truncated extra slot")
  IO.println "clustered declarations, relocated roots, projection and independent key predicates passed"
