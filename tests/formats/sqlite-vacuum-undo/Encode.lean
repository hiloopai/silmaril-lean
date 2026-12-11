module

import Silmaril.Formats.Sqlite.Vacuum.Undo.Defs
meta import Silmaril.Formats.Sqlite.Vacuum.Undo.Defs

open Silmaril.Formats.Sqlite

/-- Test driver. Fixed nonce near wraparound, output to a new scratch file. -/
public def main (args : List String) : IO UInt32 := do
  let [source, sector, target] := args | return 2
  let some size := sector.toNat? | return 2
  let bytes ← IO.FS.readBinFile source
  let some journal := Vacuum.Undo.encode? ⟨bytes⟩ size 0xfffffff0 | return 1
  IO.FS.withFile target .writeNew fun file => file.write journal.data
  return 0
