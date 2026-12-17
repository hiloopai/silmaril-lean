module

import Lean

/-!
Independent Silmaril audit of [Neel Krishnaswami's false-flag port](../../../docs/ssa/ssa-v2/krishnaswami-unif-false.md).
Load the compiled client as well as the API, including non-exported proofs.
-/

open Lean

private def api := `Silmaril.SSA.KrishnaswamiUnifFalse
private def impl := `Silmaril.Proofs.SSA.KrishnaswamiUnifFalse
private def version := `SSA.Vc89fc0e2

private def theoremInfo (env : Environment) (n : Name) : IO TheoremVal := do
  let some (.thmInfo c) := env.find? n | throw <| IO.userError s!"Missing theorem {n}"
  return c

private def binders : Expr → List (Name × BinderInfo)
  | .forallE n _ body info => (n.eraseMacroScopes, info) :: binders body
  | .mdata _ body => binders body
  | _ => []

private def checkSignature (x y : TheoremVal) : IO Unit := do
  unless x.levelParams == y.levelParams && x.type == y.type && binders x.type == binders y.type do
    throw <| IO.userError s!"Signature mismatch for {x.name} and {y.name}"

private def checkTable (env publicEnv : Environment) : IO (NameMap Name) := do
  let rows ← IO.FS.lines "docs/ssa/ssa-v2/unif-false-names.tsv"
  let mut wanted : NameMap Name := {}
  for row in rows[1:] do
    let [mod, line, src, header, dst, proof] := row.splitOn "\t"
      | throw <| IO.userError "Expected six columns"
    let n := dst.toName
    let group := mod.toName.replacePrefix `SSA.SC .anonymous
    unless line.toNat?.isSome && src.toName.replacePrefix `SSA version == n &&
        header.toName == api ++ group ++ `Thms && !wanted.contains n do
      throw <| IO.userError s!"Invalid row for {src}"
    let th ← theoremInfo env n
    unless (publicEnv.find? n).isSome do throw <| IO.userError s!"Hidden theorem {n}"
    wanted := wanted.insert n header.toName
    if proof == "-" then continue
    let p := proof.toName
    let body ← theoremInfo env p
    checkSignature th body
    unless !(publicEnv.find? p).isSome && !wanted.contains p &&
        th.value.eta == mkConst p (th.levelParams.map Level.param) do
      throw <| IO.userError s!"Unexpected forwarding proof for {n}"
    wanted := wanted.insert p (impl ++ group)
  unless rows.size == 10 && wanted.size == 15 do
    throw <| IO.userError "Expected nine public names and six implementations"
  checkSignature (← theoremInfo env `SSA.V029ee33c.Ref.CDerOn.soundIn)
    (← theoremInfo env `SSA.Vc89fc0e2.Ref.CDerOn.soundIn)
  return wanted

-- Enumerate declarations in their owning modules. Environment lookup alone
-- would miss competing declarations in separately compiled files.
private def generatedLemma (n : Name) : Bool :=
  let leaf := n.getString!
  leaf == "congr_simp" || ["eq_", "hcongr_"].any fun pre =>
    leaf.startsWith pre && (leaf.drop pre.length).toString.toNat?.isSome

private def audit (env : Environment) (wanted : NameMap Name) : IO Unit := do
  let mut found : NameHashSet := {}
  let mut todo := #[]
  for root in [api, impl] do
    forEachModuleInDir (root.toString.replace "." "/") fun suffix => do
      unless (env.getModuleIdx? (root ++ suffix)).isSome do
        throw <| IO.userError s!"Unreached module {root ++ suffix}"
  for m in env.header.modules, data in env.header.moduleData do
    let ours := api.isPrefixOf m.module || impl.isPrefixOf m.module
    unless ours || m.module == `Client do continue
    unless m.importAll && m.hasData && data.isModule do
      throw <| IO.userError s!"Incomplete module {m.module}"
    for dep in data.imports do
      if (`Silmaril.Proofs).isPrefixOf dep.module &&
          (dep.isExported || !impl.isPrefixOf dep.module) then
        throw <| IO.userError s!"Unexpected proof import in {m.module}"
    for c in data.constants do
      todo := todo.push c
      if ours && !c.name.isInternal then
        unless wanted.find? c.name == some m.module && !found.contains c.name do
          throw <| IO.userError s!"Unexpected owner for {c.name} in {m.module}"
        found := found.insert c.name
  unless found.size == wanted.size do throw <| IO.userError "Incomplete table coverage"
  let roots := todo.size
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut seen : NameHashSet := {}
  while let some c := todo.back? do
    todo := todo.pop
    if seen.contains c.name then continue
    seen := seen.insert c.name
    if c.isUnsafe || (c.isAxiom && !allowed.contains c.name) then
      throw <| IO.userError s!"Unapproved dependency {c.name}"
    let mut used := c.getUsedConstantsAsSet
    if let .inductInfo i := c then
      for ctor in i.ctors do used := used.insert ctor
    for n in used do
      unless seen.contains n do
        let some d := env.find? n | throw <| IO.userError s!"Missing dependency {n}"
        todo := todo.push d
  let mut owners : NameHashSet := {}
  let mut repeats := 0
  for data in env.header.moduleData do
    for c in data.constants do
      unless seen.contains c.name do continue
      -- Lean generates some equation and congruence lemmas on demand in multiple imports.
      -- Check every copy against the resolved type AND value, including the first copy.
      let canonical := (env.find? c.name).get!
      unless canonical.type == c.type && canonical.value? true == c.value? true do
        throw <| IO.userError s!"Conflicting declaration of {c.name}"
      if owners.contains c.name then
        unless c.isTheorem && generatedLemma c.name && !wanted.contains c.name do
          throw <| IO.userError s!"Duplicate owner of {c.name}"
        repeats := repeats + 1
      owners := owners.insert c.name
  unless owners.size == seen.size do throw <| IO.userError "Missing declaration owners"
  IO.println s!"{found.size} port declarations, {roots} roots including the client, {owners.size} dependencies"
  IO.println s!"Unique owners apart from {repeats} identical generated lemma occurrences"
  IO.println s!"Transitive axioms {allowed.filter seen.contains}"

public def main : IO Unit := do
  initSearchPath (← findSysroot)
  let root := api ++ `Thms
  let env ← importModules #[{module := root}, {module := `Client}] {} (level := .private)
  let visible ← importModules #[{module := root}] {} (level := .exported)
  audit env (← checkTable env visible)
