module

meta import Lean.Elab.Command
meta import Lean.Util.FoldConsts

/-! Inspect private proof bodies as in the SSA run-typing audit. Check that
the concrete transfer actually invokes Neel Krishnaswami's `back_inf`. -/

open Lean

run_cmd do
  let api := `Silmaril.SSA.StandardLazyBack
  let proofs := `Silmaril.Proofs.SSA.StandardLazyBack
  let client := `tests.ssa.«standard-lazy-back».Clients
  let env ← importModules #[{module := client}] {} (level := .private)
  for topic in [api, proofs] do
    forEachModuleInDir (topic.toString.replace "." "/") fun suffix => do
      unless (env.getModuleIdx? (topic ++ suffix)).isSome do
        throwError "Missing module {topic ++ suffix}"
  let mut todo : Array Name := #[]
  for m in env.header.modules, data in env.header.moduleData do
    unless api.isPrefixOf m.module || proofs.isPrefixOf m.module || m.module == client do continue
    unless data.isModule && m.importAll && m.hasData do throwError "Missing bodies in {m.module}"
    if api.isPrefixOf m.module then
      for dep in data.imports do
        if dep.isExported && (`Silmaril.Proofs).isPrefixOf dep.module then
          throwError "{m.module} exposes {dep.module}"
    for c in data.constants do
      unless env.getModuleIdxFor? c.name == env.getModuleIdx? m.module do
        -- Lean can regenerate identical equations and match congruences from imported definitions.
        let last := c.name.getString!
        let generated := last == "congr_simp" || ["eq_", "congr_eq_", "hcongr_"].any fun pre =>
          last.startsWith pre && (last.drop pre.length).toString.toNat?.isSome
        unless c.isTheorem && generated && env.find? c.name == some c do
          throwError "Incorrect owner for {c.name}"
      todo := todo.push c.name
  let roots := todo.size
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut seen : NameHashSet := {}
  while let some n := todo.back? do
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some c := env.find? n | throwError "Missing dependency {n}"
    if c.isUnsafe || c.isPartial || (c.isAxiom && !allowed.contains n) then
      throwError "Disallowed dependency {n}"
    for d in c.getUsedConstantsAsSet do todo := todo.push d
    if let .inductInfo i := c then
      for d in i.all ++ i.ctors do todo := todo.push d
    if let .recInfo r := c then
      for d in r.all do todo := todo.push d
      for rule in r.rules do
        for d in rule.rhs.getUsedConstantsAsSet do todo := todo.push d
  let transfer := `SSA.StandardLazyBack.Quiet.transfer
  let proof := `SSA.StandardLazyBack.Proofs.Quiet.transfer
  for (n, d) in [(transfer, proof), (proof, `SSA.V292a0645.SC.Pool.back_inf)] do
    let some thm := env.find? n | throwError "Missing theorem {n}"
    let some body := thm.value? true | throwError "Missing proof of {n}"
    unless thm.isTheorem && body.getUsedConstantsAsSet.contains d do
      throwError "{n} does not apply {d}"
  logInfo m!"Checked {roots} roots and {seen.size} constants. Axioms {allowed.filter seen.contains}"
