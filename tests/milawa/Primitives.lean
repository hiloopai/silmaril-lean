module

import Silmaril.ProofFormats.Milawa.Defs
meta import Silmaril.ProofFormats.Milawa.Defs

open Silmaril.Milawa

private def verdict (setup data : Object) : Except String Bool := do
  match setup, data with
  | .symbol "ORDP", .cons value (.symbol "NIL") =>
    return value.ordp
  | .symbol "ORD<", .cons a (.cons b (.symbol "NIL")) =>
    return a.ordLess b
  | .cons (.symbol "INDUCTION-CONTEXT") axioms, appeal =>
    let axioms := prefixContext.axioms ++ (← Wire.decodeFormulas axioms)
    return match Wire.decodeAppeal appeal with
      | .ok proof => proof.check { prefixContext with axioms, baseEval := true, induction := true }
      | .error _ => false
  | overrides, appeal =>
    let arities := (← Wire.decodeArities overrides) ++ prefixContext.arities
    return match Wire.decodeAppeal appeal with
      | .ok proof => proof.check { prefixContext with arities, baseEval := true }
      | .error _ => false

private def checkCase : Object → Except String String
  | .cons (.symbol name) (.cons (.symbol want) (.cons setup (.cons data (.symbol "NIL")))) => do
    if want != "T" && want != "NIL" && want != "OUTSIDE-PROFILE" then
      throw s!"invalid expected verdict for {name}"
    let actual ← verdict setup data
    if actual != (want == "T") then
      throw s!"unexpected verdict for {name}: {actual}"
    if want == "OUTSIDE-PROFILE" then
      return s!"{name} outside-profile"
    return s!"{name} {if actual then "accept" else "reject"}"
  | _ => throw "invalid differential fixture"

private def checkCases : Object → Except String (List String)
  | .symbol "NIL" => pure []
  | .cons head tail => return (← checkCase head) :: (← checkCases tail)
  | _ => throw "invalid differential fixture list"

public def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "usage: Primitives.lean <fixture>")
  let fixture ← IO.ofExcept (Wire.readObject (← IO.FS.readFile path))
  for line in ← IO.ofExcept (checkCases fixture) do
    IO.println line
  return 0
