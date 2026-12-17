module

import Lean

/-! Compare named arguments of Neel Krishnaswami's declarations in separate toolchains. -/

open Lean

private def names : Expr → List String
  | .forallE n _ body _ => n.eraseMacroScopes.toString :: names body
  | .mdata _ body => names body
  | _ => []

public def main (args : List String) : IO Unit := do
  let side :: map :: roots := args | throw <| IO.userError "Expected side, table and roots"
  unless ["source", "target"].contains side && !roots.isEmpty do
    throw <| IO.userError "Expected source or target with nonempty roots"
  initSearchPath (← findSysroot)
  let env ← importModules (roots.toArray.map fun n => {module := n.toName}) {} (level := .private)
  for line in ← IO.FS.lines map do
    let [src, dst] := line.splitOn "\t" | throw <| IO.userError "Expected two names"
    let n := if side == "source" then src else dst
    let some c := env.find? n.toName | throw <| IO.userError s!"Missing {n}"
    IO.println (String.intercalate "\t" (src :: names c.type))
