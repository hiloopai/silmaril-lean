module

import Lean

/-! Compare Neel Krishnaswami's complete F0 file at 1eb1e67f with the
split API. Run once per toolchain, then compare the two outputs. -/

open Lean

private def src := `SSA.SC.Thread.PoolUnifLeft
private def dst := `Silmaril.SSA.KrishnaswamiUnifLeft.Thread.PoolUnifLeft

-- Earlier SC pool declarations live in SSA.Pool. Keep the twelve new names.
private def target (newNames : NameHashSet) (n : Name) :=
  if newNames.contains n then n else n.replacePrefix `SSA.SC.Pool `SSA.Pool

-- Use de Bruijn indices. Keep every binder's name and kind.
private partial def encode (f : Name → Name) (e : Expr) : IO Json := do
  let go := encode f
  match e with
  | .mdata _ b => go b
  | .bvar i => return toJson i
  | .const n us => return toJson ("const", f n, reprStr us)
  | .sort u => return toJson ("sort", reprStr u)
  | .proj n i b => return toJson ("proj", f n, i, ← go b)
  | .app a b => return Json.arr #[← go a, ← go b]
  | .forallE n t b k => return toJson ("pi", n.eraseMacroScopes, reprStr k, ← go t, ← go b)
  | .lam n t b k => return toJson ("lam", n.eraseMacroScopes, reprStr k, ← go t, ← go b)
  | _ => throw <| IO.userError "Unexpected expression in signature or definition"

public def main (args : List String) : IO Unit := do
  let source ← match args with
    | ["source"] => pure true
    | ["port"] => pure false
    | _ => throw <| IO.userError "Expected source or port"
  initSearchPath (← findSysroot)
  let mod := if source then src else dst ++ `Thms
  let env ← importModules #[{module := mod}] {} (level := .private)
  let mut decls : Array ConstantInfo := #[]
  let mut names : NameHashSet := {}
  for m in env.header.modules, data in env.header.moduleData do
    unless m.module == mod || (!source && m.module == dst ++ `Defs) do continue
    for c in data.constants do
      decls := decls.push c
      names := names.insert c.name
  unless decls.size == 12 && names.size == 12 do throw <| IO.userError "Wrong inventory"
  let f := if source then target names else id
  for c in decls.qsort (fun a b => a.name.toString < b.name.toString) do
    let value ← match c with
      | .defnInfo d => encode f d.value
      | .thmInfo _ => pure Json.null
      | _ => throw <| IO.userError s!"Unexpected kind at {c.name}"
    IO.println (toJson (c.name, c.levelParams, ← encode f c.type, value)).compress
