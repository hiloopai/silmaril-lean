module

meta import Lean.Elab.Command
meta import Lean.Util.FoldConsts

/-! Extend the StageValid audit to the reader and StageLink. Include private
bodies, constructors and generated recursor rules. -/

open Lean

run_cmd do
  let api := `Silmaril.SSA.StageReader
  let tests := `tests.ssa.«stage-reader»
  let link := `Silmaril.SSA.StageLink
  let groups := [api, `Silmaril.Proofs.SSA.StageReader, tests, link, `Silmaril.Proofs.SSA.StageLink,
    `tests.ssa.«stage-link»]
  let env ← importModules #[{module := tests ++ `Replay}] {} (level := .private)
  for g in groups do
    forEachModuleInDir (g.toString false |>.replace "." "/") fun f => do
      if (`tests.ssa).isPrefixOf g && f == `Audit then return
      unless (env.getModuleIdx? (g ++ f)).isSome do throwError "Missing module {g ++ f}"
  let mut roots : NameHashSet := {}
  for m in env.header.modules, data in env.header.moduleData do
    if groups.any (·.isPrefixOf m.module) then
      unless data.isModule && m.hasData && m.importAll do throwError "Missing bodies in {m.module}"
      if api.isPrefixOf m.module || link.isPrefixOf m.module then
        for i in data.imports do
          if i.isExported && (`Silmaril.Proofs).isPrefixOf i.module then
            throwError "Exported implementation {i.module}"
      for c in data.constants do
        roots := roots.insert c.name
  if roots.size == 0 then throwError "No StageReader declarations"
  let mut owners : NameMap Name := {}
  for m in env.header.modules, data in env.header.moduleData do
    for c in data.constants do
      if roots.contains c.name then
        if let some old := owners.find? c.name then
          throwError "Duplicate {c.name} in {old} and {m.module}"
        owners := owners.insert c.name m.module
  let mut todo := roots.toList.toArray
  let mut seen : NameHashSet := {}
  let mut axs : NameHashSet := {}
  while let some n := todo.back? do
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some c := env.find? n | throwError "Missing dependency {n}"
    if c.isPartial || c.isUnsafe then throwError "Partial or unsafe dependency {n}"
    if c.isAxiom then
      unless [`Classical.choice, `propext, `Quot.sound].contains n do throwError "Unapproved axiom {n}"
      axs := axs.insert n
    for k in c.getUsedConstantsAsSet do todo := todo.push k
    if let .inductInfo i := c then
      for k in i.all ++ i.ctors do todo := todo.push k
    if let .recInfo r := c then
      for k in r.all do todo := todo.push k
      for rule in r.rules do
        todo := todo.push rule.ctor
        for k in rule.rhs.getUsedConstantsAsSet do todo := todo.push k
  logInfo m!"{roots.size} unique roots, {seen.size} dependencies including roots, axioms {axs.toList}"
