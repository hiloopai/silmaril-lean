module

meta import Lean.Elab.Command
meta import Lean.Util.FoldConsts

/-! Audit the new S7 clients together with the historical ones. Read private
proof bodies for dependency checking only. Neel Krishnaswami's declarations
must retain their original owners. See [the notice](../../../NOTICES/KrishnaswamiSSA/README.md). -/

open Lean

run_cmd do
  let api := `Silmaril.SSA.ForkPastTyping
  let proofs := `Silmaril.Proofs.SSA.ForkPastTyping
  let env ← importModules #[{module := api ++ `Examples},
    {module := `Silmaril.SSA.ThreadS7.Examples}] {} (level := .private)
  for topic in [api, proofs] do
    forEachModuleInDir (topic.toString.replace "." "/") fun suffix => do
      unless (env.getModuleIdx? (topic ++ suffix)).isSome do
        throwError "missing module {topic ++ suffix}"
  let mut owners : NameMap Name := {}
  for (file, names) in [
      (`Defs, [`Loc, `Tid, `Output, `empty, `generate, `finish, `early, `late, `apart]),
      (`Thms, [`prefix_total, `schema, `early_total, `late_diagonal, `late_untypable]),
      (`Examples, [`Examples.total_counterexample, `Examples.partial_counterexample])] do
    for name in names do
      owners := owners.insert (`SSA.ForkPastTyping ++ name) (api ++ file)
  for (name, file) in [(`CLaw.forkPast, `EqLaw), (`CTm.Local, `EqLaw),
      (`CDer.fork, `Rules), (`CDer.forkTotal, `Rules), (`CDer.new, `Rules)] do
    owners := owners.insert (`SSA.Ref ++ name) (`Silmaril.SSA.Krishnaswami.Conc ++ file ++ `Thms)
  owners := owners.insert `SSA.ThreadS7.return_child `Silmaril.SSA.ThreadS7.Thms
  let mut found : NameHashSet := {}
  let mut pending := #[]
  for m in env.header.modules, data in env.header.moduleData do
    let topic := api.isPrefixOf m.module || proofs.isPrefixOf m.module
    if topic then
      unless m.importAll && m.hasData && data.isModule do throwError "incomplete {m.module}"
      for dep in data.imports do
        if dep.isExported && (`Silmaril.Proofs).isPrefixOf dep.module then
          throwError "{m.module} exposes {dep.module}"
    for name in data.constNames do
      if topic then pending := pending.push name
      if let some owner := owners.find? name then
        unless m.module == owner && !found.contains name do
          throwError "unexpected or duplicate owner {m.module} for {name}"
        found := found.insert name
  for (name, owner) in owners.toList do
    unless found.contains name && env.getModuleIdxFor? name == env.getModuleIdx? owner do
      throwError "missing {name} in {owner}"
  let count := pending.size
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut seen : NameHashSet := {}
  while let some name := pending.back? do
    pending := pending.pop
    if seen.contains name then continue
    seen := seen.insert name
    let some c := env.find? name | throwError "missing dependency {name}"
    if c.isAxiom && !allowed.contains name then throwError "unexpected axiom {name}"
    for dep in c.getUsedConstantsAsSet do pending := pending.push dep
  logInfo m!"{found.size} unique owners, {count} roots, {seen.size} dependencies including roots"
  logInfo m!"Axioms {allowed.filter seen.contains}"
