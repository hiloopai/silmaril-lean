module

import Silmaril.Formats.Sqlite.File.RowUpdate.Thms
meta import Silmaril.Formats.Sqlite.File.RowUpdate.Defs
meta import Silmaril.Formats.Sqlite.BTree.Rowid.Defs

open Silmaril.Formats Silmaril.Formats.Sqlite.File.RowUpdate

#print axioms Plan.apply?_effect

/-- Test adapter. Only successful candidates go to a separate output file. -/
public def main (args : List String) : IO Unit := do
  for path in args do
    let dir : System.FilePath := path
    let read := fun name => IO.FS.readBinFile (dir / name)
    let some id := (← IO.FS.readFile (dir / "key")).toInt?
      | throw (IO.userError "invalid rowid")
    let input : Bytes := ⟨← read "input"⟩
    let current : Bytes := ⟨← read "current"⟩
    let request : Request := ⟨id.toInt64, ⟨← read "old"⟩, ⟨← read "new"⟩⟩
    match prepare? input request with
    | none => IO.println s!"{dir} refused"
    | some plan =>
      match plan.apply? current with
      | none => IO.println s!"{dir} stale"
      | some out =>
        IO.FS.writeBinFile (dir / "candidate") out.data
        IO.println s!"{dir} accepted"
