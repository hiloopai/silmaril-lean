module

import Lean
import Lean.Util.FoldConsts

/-! Inspect the three inline author proofs, including private module data.
`check.py` can run the same export on either pinned Lean toolchain. -/

open Lean

private def source := `SSA.RA.SoundUnifFalse
private def root := `Silmaril.SSA.KrishnaswamiRAUnifFalse
private def header := root ++ `RA.SoundUnifFalse.Thms

-- All three declarations are monomorphic. Keep level arguments, projections,
-- binder names and kinds. Bound variables are de Bruijn indices.
private def encode (e : Expr) (a : Array String := #[]) : Array String :=
  match e with
  | .bvar i => a.push ("var " ++ toString i)
  | .sort u => a.push ("sort " ++ reprStr u)
  | .const n us => (a.push ("name " ++ n.toString)).push ("const " ++ reprStr us)
  | .proj n i x => encode x ((a.push ("name " ++ n.toString)).push ("proj " ++ toString i))
  | .app f x => encode x (encode f (a.push "app"))
  | .lam n t b k => encode b (encode t (a.push s!"lam {n.eraseMacroScopes} {reprStr k}"))
  | .forallE n t b k => encode b (encode t (a.push s!"forall {n.eraseMacroScopes} {reprStr k}"))
  | .letE n t v b d => encode b (encode v (encode t (a.push s!"let {n.eraseMacroScopes} {d}")))
  | .lit v => a.push ("lit " ++ reprStr v)
  | .mdata _ x => encode x a
  | .fvar _ | .mvar _ => panic! "Open expression"

private def inspect (env : Environment) (owner : Name) (wanted : Array Name) : IO Unit := do
  let mut seen : NameHashSet := {}
  for m in env.header.modules, data in env.header.moduleData do
    for c in data.constants do
      if m.module == owner || root.isPrefixOf m.module || wanted.contains c.name then
        unless m.module == owner && wanted.contains c.name && !seen.contains c.name do
          throw <| IO.userError s!"Unexpected declaration or owner for {c.name} in {m.module}"
        seen := seen.insert c.name
  unless seen.size == 3 do throw <| IO.userError "Missing declaration"

private def audit (env : Environment) (names : Array Name) : IO Unit := do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut seen : NameHashSet := {}
  let mut todo := names
  while let some n := todo.back? do
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some c := env.find? n | throw <| IO.userError s!"Missing {n}"
    if c.isAxiom && !allowed.contains n then throw <| IO.userError s!"Unexpected axiom {n}"
    for dep in c.getUsedConstantsAsSet do
      unless seen.contains dep do todo := todo.push dep
  IO.println s!"{seen.size} reachable constants. Axioms {allowed.filter seen.contains}."

public def main (args : List String) : IO Unit := do
  let [mode, table, dest] := args | throw <| IO.userError "Expected mode, name table and output"
  unless ["port", "source"].contains mode do throw <| IO.userError "Unknown mode"
  let port := mode == "port"
  let base := if port then root ++ `Thms else source
  let owner := if port then header else source
  let mut names := #[]
  for line in ← IO.FS.lines table do
    let [a, b] := line.splitOn "\t" | throw <| IO.userError "Invalid name table"
    names := names.push (if port then b.toName else a.toName)
  unless names.size == 3 do throw <| IO.userError "Expected three names"
  initSearchPath (← findSysroot)
  if port then
    let visible ← importModules #[{module := base}] {} (level := .exported)
    inspect visible owner names
  let env ← importModules #[{module := base}] {} (level := .private)
  inspect env owner names
  audit env names
  let out ← IO.FS.Handle.mk dest .write
  for n in names do
    let some (.thmInfo c) := env.find? n | throw <| IO.userError s!"Expected theorem {n}"
    unless c.levelParams.isEmpty do throw <| IO.userError s!"Unexpected universes on {n}"
    out.putStrLn (Json.arr #[toJson n.toString, toJson (encode c.type), toJson (encode c.value)]).compress
