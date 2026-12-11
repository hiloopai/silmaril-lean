module

import Silmaril.Logic.Lem.Datatype.Positive.Branching.Example
meta import Silmaril.Logic.Lem.Datatype.Positive.Branching.Example

open Silmaril.Logic.Lem.Datatype.Positive.Branching.Example

/-- Export the same bytes that the kernel-checked file parser read. -/
public def main (args : List String) : IO Unit := do
  let [dest] := args | throw (IO.userError "expected an output filename")
  let [file] := src.val | throw (IO.userError "expected one Lem file")
  IO.FS.writeFile dest file.source
