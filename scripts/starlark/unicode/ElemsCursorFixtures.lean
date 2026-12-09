module

import Silmaril.Languages.Starlark.Frontend.Module.StringElemsCursorChecks
meta import Silmaril.Languages.Starlark.Frontend.Module.StringElemsCursorChecks

open Silmaril.Languages.Starlark.Frontend.Module

public def main (args : List String) : IO Unit := do
  let [output] := args | throw (IO.userError "expected a fixture output directory")
  let dir : System.FilePath := output
  for (name, source) in [("iteration", elemsIterationSource), ("unpack-short", elemsUnpackFault),
      ("unpack-long", elemsLongUnpackFault), ("arity", elemsArityFault), ("mapping", elemsMappingFault),
      ("plain", elemsPlainStringFault), ("update", elemsUpdateFault), ("join", elemsJoinReassembly)] do
    IO.FS.writeFile (dir / (name ++ ".star")) source
