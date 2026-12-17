module

import Lean

/-!
# Check the two run-renaming modules by Neel Krishnaswami

The ownership check needs only the public library. With `--compare`,
`check_rename_run.py` also supplies the unsplit modules at 4a624ed5.
-/

open Lean

private def root := `Silmaril.SSA.KrishnaswamiRenameRun
private def proofs := `Silmaril.Proofs.SSA.KrishnaswamiRenameRun

private def groups : List (Name × Name × List Name) := [
  (`SSA.Sys, `Run.SysRename.Defs, [`into, `Renames, `Renamed]),
  (`SSA.Sys, `Run.SysRename.Thms, [
    `Reach.of_into, `Reach.into_mem, `Inf.of_into, `Div.of_into, `exists_perm_into,
    `Renames.reach, `Renames.bound_mono, `Renames.act_congr, `Renames.extend,
    `Renames.reach_into, `Inf.rename, `Div.rename]),
  (`SSA.SC.Pool, `Thread.PoolRenameRun.Thms, [
    `renames_sys, `Infs.rename, `Div.rename_pool, `Infs.within])
]

private def owners (env : Environment) : IO Unit := do
  let mut expected : Std.HashMap Name Name := {}
  for (ns, stem, names) in groups do
    for n in names do expected := expected.insert (ns ++ n) (root ++ stem)
  for (n, m) in [
    (`SSA.Sys, `Silmaril.SSA.Krishnaswami.Run.Sys.Defs),
    (`SSA.Pool.Known, `Silmaril.SSA.Krishnaswami.Thread.PoolEnv.Defs),
    (`SSA.Pool.stSmul, `Silmaril.SSA.Krishnaswami.Thread.PoolRename.Defs),
    (`SSA.Pool.sys_smul, `Silmaril.SSA.Krishnaswami.Thread.PoolRename.Thms)] do
    expected := expected.insert n m
  let mut seen : NameHashSet := {}
  for m in env.header.modules, data in env.header.moduleData do
    for c in data.constants do
      if let some owner := expected[c.name]? then
        unless m.module == owner && !seen.contains c.name && (env.find? c.name).isSome do
          throw <| IO.userError s!"Unexpected owner or visibility at {c.name}"
        seen := seen.insert c.name
  unless seen.size == expected.size do throw <| IO.userError "Missing declaration"
  IO.println s!"Checked {seen.size} unique public owners."

private def constants (env : Environment) (roots : List Name) : IO (Array ConstantInfo) := do
  let mut cs := #[]
  for m in env.header.modules, data in env.header.moduleData do
    if roots.any (·.isPrefixOf m.module) then
      unless m.importAll && m.hasData do throw <| IO.userError s!"Missing bodies in {m.module}"
      cs := cs ++ data.constants
  return cs

private def sourceName (n : Name) : Name := Id.run do
  let k := privateToUserName n
  for ns in [`SSA.Sys, `SSA.SC.Pool] do
    if (ns ++ `Proofs).isPrefixOf k then return k.replacePrefix (ns ++ `Proofs) ns
  return k

-- Keep binder names and implicitness in signatures. Macro scopes
-- and metadata can differ between separate elaborations.
private def signature : Expr → Expr
  | .forallE n t b i => .forallE n.eraseMacroScopes (signature t) (signature b) i
  | .lam n t b i => .lam n.eraseMacroScopes (signature t) (signature b) i
  | .app f a => .app (signature f) (signature a)
  | .mdata _ b => signature b
  | e => e

private def compareSource (port src : Environment) : IO Unit := do
  let orig ← constants src [`PinnedSysRename, `PinnedPoolRenameRun]
  let copied ← constants port [root, proofs]
  let mut index : Std.HashMap Name ConstantInfo := {}
  for c in orig do
    let n := sourceName c.name
    if index.contains n then throw <| IO.userError s!"Duplicate source name {n}"
    index := index.insert n c
  let mut names : Std.HashMap Name Name := {}
  let mut wrappers : Std.HashMap Name Name := {}
  for (ns, stem, nsList) in groups do
    if stem == `Run.SysRename.Defs then continue
    for n in nsList do wrappers := wrappers.insert (ns ++ n) (ns ++ `Proofs ++ n)
  for c in copied do
    let some a := index[sourceName c.name]? | throw <| IO.userError s!"Extra {c.name}"
    if isPrivateName a.name != isPrivateName c.name then throw <| IO.userError s!"Visibility at {c.name}"
    names := names.insert c.name a.name
  let rename (e : Expr) := e.replace fun a => match a with
    | .const n us => (names[n]?).map (mkConst · us)
    | _ => none
  let mut seen : NameHashSet := {}
  for c in copied do
    let a := index[sourceName c.name]!
    unless a.isTheorem == c.isTheorem && a.isDefinition == c.isDefinition &&
        a.levelParams == c.levelParams && (signature a.type).equal (signature (rename c.type)) do
      throw <| IO.userError s!"Kind, universe or signature mismatch at {c.name}"
    if let some impl := wrappers[c.name]? then
      let target := mkConst impl (c.levelParams.map mkLevelParam)
      unless c.isTheorem && (c.value? true).map Expr.eta == some target do
        throw <| IO.userError s!"Header at {c.name} does not forward to {impl}"
    else
      if seen.contains a.name then throw <| IO.userError s!"Duplicate implementation at {a.name}"
      seen := seen.insert a.name
      unless a.value? true == (c.value? true).map rename do
        throw <| IO.userError s!"Body mismatch at {c.name}"
  unless seen.size == orig.size && copied.size == orig.size + wrappers.size do
    throw <| IO.userError "Incomplete port"
  IO.println s!"Compared {seen.size} source constants and {wrappers.size} forwarding theorems."

public def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let imports : Array Import := #[{module := root ++ `Thms}]
  owners (← importModules imports {} (level := .exported))
  match args with
  | [] => pure ()
  | ["--compare"] =>
    let port ← importModules imports {} (level := .private)
    let src ← importModules #[{module := `PinnedPoolRenameRun}] {} (level := .private)
    compareSource port src
  | _ => throw <| IO.userError "Expected no argument or --compare"
