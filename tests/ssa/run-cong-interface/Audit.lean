module

meta import Lean.Elab.Command
meta import Lean.Util.FoldConsts

/-! Check ownership of the §4.15 interface and audit all of its proof
dependencies, including opaque bodies hidden by ordinary imports. -/

open Lean

run_cmd do
  let api := `Silmaril.SSA.RunCong.Interface
  let proofs := `Silmaril.Proofs.SSA.RunCong.Interface
  let env ← importModules #[{module := api ++ `Thms}] {} (level := .private)
  for topic in [api, proofs] do
    forEachModuleInDir (topic.toString.replace "." "/") fun suffix => do
      unless (env.getModuleIdx? (topic ++ suffix)).isSome do
        throwError "Missing module {topic ++ suffix}"
  for (name, owner) in [
      (`SSA.Designated.SC.EqSem, `Silmaril.SSA.KrishnaswamiDesignations.Conc.EqSem.Defs),
      (`SSA.Designated.SC.PoolRelR, `Silmaril.SSA.KrishnaswamiOpSpecs.Conc.EqPoolR.Defs),
      (`SSA.Designated.SC.EqSemRuns, api ++ `Defs),
      (`SSA.Designated.SC.PoolRelRuns, api ++ `Defs),
      (`SSA.Designated.SC.EqSemRuns.poolOf, api ++ `Thms)] do
    let some idx := env.getModuleIdxFor? name | throwError "Missing declaration {name}"
    unless some idx == env.getModuleIdx? owner do throwError "{owner} does not own {name}"
  let mut pending := #[]
  for m in env.header.modules, data in env.header.moduleData do
    unless api.isPrefixOf m.module || proofs.isPrefixOf m.module do continue
    unless m.importAll && m.hasData && data.isModule do throwError "Incomplete {m.module}"
    for dep in data.imports do
      if dep.isExported && (`Silmaril.Proofs).isPrefixOf dep.module then
        throwError "{m.module} exposes {dep.module}"
    for c in data.constants do pending := pending.push c.name
  let count := pending.size
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut seen : NameHashSet := {}
  while let some name := pending.back? do
    pending := pending.pop
    if seen.contains name then continue
    seen := seen.insert name
    let some c := env.find? name | throwError "Missing dependency {name}"
    if c.isAxiom && !allowed.contains name then throwError "Forbidden axiom {name}"
    for dep in c.getUsedConstantsAsSet do pending := pending.push dep
  logInfo m!"Checked owners and {count} declarations. Axioms {allowed.filter seen.contains}"
