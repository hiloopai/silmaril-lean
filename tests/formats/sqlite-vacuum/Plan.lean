module

import Silmaril.Formats.Sqlite.Vacuum.InPlace.Defs
meta import Silmaril.Formats.Sqlite.Vacuum.InPlace.Defs

open Silmaril.Formats.Sqlite

/-- Interpretation of exactly the two tables in the stock integrated fixture. -/
private def interp : Integrity.Interpretation
  | "CREATE TABLE t(id INTEGER PRIMARY KEY,n INTEGER NOT NULL,x)" =>
      some (.table ⟨"t", 3, some 0, [1], [1], []⟩)
  | "CREATE TABLE u(id INTEGER PRIMARY KEY,y)" =>
      some (.table ⟨"u", 2, some 0, [], [], []⟩)
  | _ => none

public def main (args : List String) : IO UInt32 := do
  let [target] := args | return 2
  let dir := System.FilePath.mk "Silmaril/Formats/Sqlite/Integrity/Integrated/data"
  for name in ["indexed", "overflow", "freelist"] do
    let bytes ← IO.FS.readBinFile (dir / (name ++ ".db"))
    let .error (.unsupported _) := Vacuum.InPlace.prepare interp ⟨bytes⟩
      | throw (IO.userError s!"expected unsupported: {name}")
  let bytes ← IO.FS.readBinFile (dir / "integrated.db")
  let .error (.unsupported _) := Vacuum.InPlace.prepare (fun _ => none) ⟨bytes⟩
    | throw (IO.userError "missing interpretation was not refused")
  let unused := (bytes ++ (⟨Array.replicate 512 0⟩ : ByteArray)).set! 31 6
  let .error (.invalid (.ownership [.neverUsed 6])) := Vacuum.InPlace.prepare interp ⟨unused⟩
    | throw (IO.userError "unclaimed page was not invalid")
  match Vacuum.InPlace.prepare interp ⟨bytes⟩ with
  | .error err => throw (IO.userError (reprStr err))
  | .ok candidate =>
      IO.FS.withFile target .writeNew fun file => file.write candidate.bytes.data
      return 0
