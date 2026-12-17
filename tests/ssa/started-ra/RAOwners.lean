module

public import Lean
import Lean.Util.FoldConsts

/-!
Silmaril checks of versioned release–acquire imports for
[Neel Krishnaswami's SSA-v2](../../../NOTICES/KrishnaswamiSSA/README.md).
The public environment checks visibility. The private environment supplies the proof bodies.
-/

open Lean

namespace RAOwners

private def info (env : Environment) (n : Name) : IO ConstantInfo := do
  let some c := env.find? n | throw <| IO.userError s!"Missing {n}"
  return c

/-- Require the specified constants directly in the proof term. -/
public def uses (env : Environment) (n : Name) (deps : List Name) : IO Unit := do
  let some proof := (← info env n).value? true | throw <| IO.userError s!"No body for {n}"
  for dep in deps do
    unless proof.getUsedConstants.contains dep do throw <| IO.userError s!"{n} must use {dep}"

/-- Check a direct proof forward, including its type and universe parameters. -/
public def forward (env : Environment) (n target : Name) : IO Unit := do
  let c ← info env n
  let t ← info env target
  unless c.isTheorem && t.isTheorem && c.type == t.type && c.levelParams == t.levelParams &&
      (c.value? true).map Expr.eta == some (mkConst target (c.levelParams.map mkLevelParam)) do
    throw <| IO.userError s!"Invalid forward from {n} to {target}"

/-- Check the complete overlay, allowing an explicit list of intermediate spellings.
Audit all local constants, including helpers and the separately compiled client. -/
public def audit (api impl : Name) (path : String) (size : Nat)
    (translate : Name → Name) (intermediate : List Name := []) : IO Environment := do
  initSearchPath (← findSysroot)
  let root := api ++ `Thms
  let visible ← importModules #[{module := root}] {} (level := .exported)
  let library ← importModules #[{module := root}] {} (level := .private)
  for m in library.header.modules do
    if (`Silmaril.SSA.NativeRATotal).isPrefixOf m.module then
      throw <| IO.userError "The independent adequacy proof entered the author's import"
  let env ← importModules #[{module := `Client}] {} (level := .private)
  let mut names : NameHashSet := {}
  for row in ← IO.FS.lines path do
    let [src, dst] := row.splitOn "\t" | throw <| IO.userError "Malformed overlay"
    let n := dst.toName
    unless (`SSA).isPrefixOf src.toName && translate src.toName == n &&
        visible.contains n && !names.contains n do throw <| IO.userError s!"Invalid row for {src}"
    names := names.insert n
  unless names.size == size do throw <| IO.userError s!"Expected {size} distinct targets"
  for n in intermediate do
    unless visible.contains n && !names.contains n do throw <| IO.userError s!"Bad extra name {n}"
    names := names.insert n
  let mut todo := #[]
  let mut localNames : NameHashSet := {}
  let mut publicNames : NameHashSet := {}
  for m in env.header.modules, data in env.header.moduleData do
    let header := api.isPrefixOf m.module
    let hidden := impl.isPrefixOf m.module
    unless header || hidden || m.module == `Client do continue
    unless m.hasData && m.importAll && data.isModule do throw <| IO.userError s!"Missing {m.module}"
    for c in data.constants do
      todo := todo.push c.name
      localNames := localNames.insert c.name
      if hidden && visible.contains c.name then throw <| IO.userError s!"Exported proof {c.name}"
      let generated := names.contains c.name.getPrefix && c.name.toString.contains ".match_"
      if header && !generated && !c.name.isInternal && visible.contains c.name then
        unless names.contains c.name do throw <| IO.userError s!"Unexpected API {c.name}"
        publicNames := publicNames.insert c.name
  unless publicNames.size == names.size do throw <| IO.userError "Incomplete public API"
  let mut found : NameHashSet := {}
  for data in env.header.moduleData do
    for n in data.constNames do
      if localNames.contains n then
        if found.contains n then throw <| IO.userError s!"Multiple owners of {n}"
        found := found.insert n
  unless found.size == todo.size do throw <| IO.userError "Missing or duplicate owner"
  IO.println s!"Checked {publicNames.size} public names and {found.size} unique local owners."
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut seen : NameHashSet := {}
  while let some n := todo.back? do
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let c ← info env n
    if c.isAxiom && !allowed.contains n then throw <| IO.userError s!"Unapproved axiom {n}"
    for dep in c.getUsedConstantsAsSet do
      unless seen.contains dep do todo := todo.push dep
  IO.println s!"Audited {seen.size} constants transitively. Axioms {allowed.filter seen.contains}."
  return env

end RAOwners
