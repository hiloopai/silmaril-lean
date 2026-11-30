module

import Silmaril.ProofFormats.Milawa.Defs
meta import Silmaril.ProofFormats.Milawa.Defs

open Silmaril.Milawa

private def checkCase : Object → Except String String
  | .cons (.symbol name) (.cons (.symbol want) (.cons overrides (.cons data (.symbol "NIL")))) => do
    if want != "T" && want != "NIL" then
      throw s!"invalid expected verdict for {name}"
    let arities := (← Wire.decodeArities overrides) ++ prefixContext.arities
    let actual := match Wire.decodeAppeal data with
      | .ok appeal => appeal.check { prefixContext with arities, baseEval := true }
      | .error _ => false
    if actual != (want == "T") then
      throw s!"unexpected verdict for {name}: {actual}"
    return s!"{name} {if actual then "accept" else "reject"}"
  | _ => throw "invalid primitive fixture"

private def checkCases : Object → Except String (List String)
  | .symbol "NIL" => pure []
  | .cons head tail => return (← checkCase head) :: (← checkCases tail)
  | _ => throw "invalid primitive fixture list"

public def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "usage: Primitives.lean <fixture>")
  let fixture ← IO.ofExcept (Wire.readObject (← IO.FS.readFile path))
  for line in ← IO.ofExcept (checkCases fixture) do
    IO.println line
  return 0
