module

import Silmaril.Formats.Sqlite.Vdbe.Snapshot.Defs
meta import Silmaril.Formats.Sqlite.Vdbe.Snapshot.Defs

open Silmaril.Formats.Sqlite

/-- Interpretation of the integrated and implicit-rowid fixtures. -/
private def interp : Integrity.Interpretation
  | "CREATE TABLE t(id INTEGER PRIMARY KEY,n INTEGER NOT NULL,x)" =>
      some (.table ⟨"t", 3, some 0, [1], [1], []⟩)
  | "CREATE TABLE u(id INTEGER PRIMARY KEY,y)" =>
      some (.table ⟨"u", 2, some 0, [], [], []⟩)
  | "CREATE TABLE t(v TEXT NOT NULL)" => some (.table ⟨"t", 1, none, [], [0], []⟩)
  | _ => none

open Vdbe

private def op (name : String) (p2 : Int := 0) : RawInstruction :=
  { opcode := .name name, p2 }

private def plain : RawProgram :=
  #[op "Init" 3, op "Vacuum", op "Halt", op "Goto" 1]

private def into (path : String) : RawProgram :=
  #[op "Init" 4, { op "String8" 1 with p4 := .text path },
    op "Vacuum" 1, op "Halt", op "Goto" 1]

public def main : IO Unit := do
  let dir := System.FilePath.mk "Silmaril/Formats/Sqlite"
  let source ← IO.FS.readBinFile (dir / "Integrity/Integrated/data/integrated.db")
  let run := Snapshot.run interp ⟨source⟩
  let .ok a := run plain | throw (IO.userError "plain")
  let .replace _ := a.effect | throw (IO.userError "expected replacement")
  unless a.state.pc == 2 && a.effect.bytes.data != source do
    throw (IO.userError "replacement or halt pc")
  let .ok b := run (into "copy.db") | throw (IO.userError "literal INTO")
  let .into path _ _ _ _ := b.effect | throw (IO.userError "expected INTO")
  unless path == "copy.db" && b.state.pc == 3 do throw (IO.userError "filename or pc")
  let v := op "Vacuum"
  for bad in [{v with p1 := 1}, {v with p2 := -1}, {v with p2 := 1},
      {v with p3 := 1}, {v with p4 := .text "x"}, {v with p5 := 1},
      {v with opcode := .identified 0 "Vacuum"}] do
    let .error .program := run (plain.set! 1 bad) | throw (IO.userError "operand")
  for p in [plain.set! 3 (op "Goto" 2), plain.set! 2 (op "Goto" 1),
      (into "x").set! 2 v, (into "x").set! 2 (op "Vacuum" 2), into "a\x00b"] do
    let .error .program := run p | throw (IO.userError "layout")
  let .error .state := run (into "") | throw (IO.userError "empty filename")
  let .error .schema := Snapshot.run (fun _ => none) ⟨source⟩ plain
    | throw (IO.userError "missing DDL")
  let implicitDb ← IO.FS.readBinFile (dir / "BTree/Rowid/data/rowid-page4096.db")
  let .error .schema := Snapshot.run interp ⟨implicitDb⟩ plain
    | throw (IO.userError "implicit rowid")
  let .error _ := Snapshot.run interp ⟨ByteArray.empty⟩ plain
    | throw (IO.userError "empty snapshot")
