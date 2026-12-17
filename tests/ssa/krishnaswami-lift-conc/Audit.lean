module

import Silmaril.SSA.KrishnaswamiLift.SC.Conc.Thms
meta import Lean.Elab.Command
meta import Lean.Util.FoldConsts

/-! Check the exact public names of Neel Krishnaswami's SC/Conc declarations
and Silmaril's two comparisons. Traverse proof bodies under private imports. -/

open Lean

run_cmd do
  let api := `Silmaril.SSA.KrishnaswamiLift.SC.Conc
  let proofs := `Silmaril.Proofs.SSA.KrishnaswamiLift.SC.Conc
  let env ← importModules #[{module := api ++ `Thms}] {} (level := .private)
  for topic in [api, proofs] do
    forEachModuleInDir (topic.toString.replace "." "/") fun suffix => do
      unless (env.getModuleIdx? (topic ++ suffix)).isSome do
        throwError "Missing module {topic ++ suffix}"
  let mut names : NameHashSet := {}
  let rows ← IO.FS.lines "tests/ssa/krishnaswami-lift-conc/names.tsv"
  for row in rows do
    let [source, target] := row.splitOn "\t" | throwError "Expected two columns in {row}"
    let n := target.toName
    unless (`SSA).isPrefixOf source.toName && source.toName.replacePrefix `SSA `SSA.V2cf150ea == n do
      throwError "Invalid mapping for {source}"
    if names.contains n then throwError "Repeated mapping for {n}"
    names := names.insert n
  unless names.size == 97 do throwError "Expected 97 source declarations"
  let ctx := `SSA.V2cf150ea.SC.CtxEqAt
  for n in [ctx ++ `ofPrevious, ctx ++ `iff_previous] do
    if names.contains n then throwError "Silmaril addition {n} in author map"
    names := names.insert n
  for n in names.toList do
    let actual ← Elab.Command.liftCoreM <| realizeGlobalConstNoOverload (mkIdent n)
    unless actual == n do throwError "{n} resolves to {actual}"
    let some c := env.find? n | throwError "Missing {n}"
    match c with
    | .defnInfo _ => unless n == ctx do throwError "Unexpected definition {n}"
    | .thmInfo _ => if n == ctx then throwError "Expected a predicate at {n}"
    | _ => throwError "Unexpected declaration kind for {n}"
  let mut owned : NameHashSet := {}
  let mut pending := #[]
  for m in env.header.modules, data in env.header.moduleData do
    let here := api.isPrefixOf m.module || proofs.isPrefixOf m.module
    if here then
      unless m.importAll && m.hasData && data.isModule do throwError "Incomplete {m.module}"
      for dep in data.imports do
        if dep.isExported && (`Silmaril.Proofs).isPrefixOf dep.module then
          throwError "{m.module} exposes {dep.module}"
    for c in data.constants do
      if names.contains c.name then
        unless api.isPrefixOf m.module && !owned.contains c.name do
          throwError "Unexpected owner {m.module} for {c.name}"
        owned := owned.insert c.name
      if here then pending := pending.push c.name
  unless owned.size == names.size do throwError "An indexed declaration has no owner"
  let count := pending.size
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut seen : NameHashSet := {}
  while let some n := pending.back? do
    pending := pending.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some c := env.find? n | throwError "Missing dependency {n}"
    if c.isAxiom && !allowed.contains n then throwError "Forbidden axiom {n}"
    for dep in c.getUsedConstantsAsSet do pending := pending.push dep
  logInfo m!"{owned.size} unique public owners, {count} local and {seen.size} reachable declarations"
  logInfo m!"Axioms {allowed.filter seen.contains}"
