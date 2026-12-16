module

import Silmaril.Dwarf.Line.Defs
meta import Silmaril.Dwarf.Line.Defs

/-! Print the matrix of a single flat, little-endian line contribution. -/

open Silmaril.Dwarf

private def dump (entry : Line.Entry) : IO Unit :=
  match entry with
  | .stop a => IO.println s!"{a} end_sequence"
  | .row row => do
    let r := row.regs
    let fields := [r.pc.address, r.line, r.column, r.file, r.isa, r.discriminator, r.pc.opIndex]
    let flags := [(r.isStmt, "is_stmt"), (r.basicBlock, "basic_block"),
                  (r.prologueEnd, "prologue_end"), (r.epilogueBegin, "epilogue_begin")]
    IO.println (String.intercalate " " (fields.map toString ++ (flags.filter Prod.fst).map Prod.snd))

public def main (args : List String) : IO Unit := do
  let [line, lineStr, str] := args
    | throw (IO.userError "Expected .debug_line, .debug_line_str and .debug_str paths")
  let bytes ← IO.FS.readBinFile line
  let names ← IO.FS.readBinFile lineStr
  let strings ← IO.FS.readBinFile str
  let ctx : Line.Context := {
    endian := .little, v4AddressSize := 8, v4CompDir := [],
    sections := fun
      | .lineStr => some names
      | .str => some strings
      | _ => none }
  match Line.decode ctx (.ofBytes bytes) with
  | .error err => throw (IO.userError (reprStr err))
  | .ok (t, rest) =>
    if rest.remaining != 0 then throw (IO.userError "Expected one contribution")
    for row in t.matrix.entries do dump row
