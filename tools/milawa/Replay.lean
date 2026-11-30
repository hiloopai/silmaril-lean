module

import Silmaril.ProofFormats.Milawa.Defs
meta import Silmaril.ProofFormats.Milawa.Defs

open Silmaril.Milawa

private def replay (text : String) : Except String (List String) := do
  let [first, second] ← Wire.readPrefix 2 text | throw "expected two VERIFY events"
  if first.name != "THEOREM-SUBSTITUTE-INTO-NOT-PEQUAL" || second.name != "THEOREM-NOT-T-OR-NOT-NIL" then
    throw "unexpected source event names or order"
  let some next := first.apply prefixContext | throw s!"rejected {first.name}"
  let some _ := second.apply next | throw s!"rejected {second.name}"
  return [first.name, second.name]

public def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "usage: Replay.lean <verified inline event file>")
  let names ← IO.ofExcept (replay (← IO.FS.readFile path))
  for name in names do
    IO.println s!"accepted {name}"
  return 0
