module

meta import Lean.Elab.Command
meta import Lean.Util.FoldConsts

/-! Check the StageObservers proof and test closure, following the StageDemand audit. -/

open Lean

run_cmd do
  let api := `Silmaril.SSA.StageObservers
  let tests := `tests.ssa.«stage-observers»
  let topics := [api, `Silmaril.Proofs.SSA.StageObservers, tests]
  let env ← importModules #[{module := tests ++ `Replay}] {} (level := .private)
  for topic in topics do
    forEachModuleInDir (topic.toString false |>.replace "." "/") fun suffix => do
      if topic == tests && suffix == `Audit then return
      unless (env.getModuleIdx? (topic ++ suffix)).isSome do
        throwError "Missing module {topic ++ suffix}"
  let mut roots : NameHashSet := {}
  for m in env.header.modules, data in env.header.moduleData do
    unless topics.any (·.isPrefixOf m.module) do continue
    unless data.isModule && m.importAll && m.hasData do throwError "Missing bodies for {m.module}"
    if api.isPrefixOf m.module then
      for dep in data.imports do
        if dep.isExported && (`Silmaril.Proofs).isPrefixOf dep.module then
          throwError "Exposed implementation {dep.module}"
    for c in data.constants do roots := roots.insert c.name
  for name in [`infs_iff_noncollecting, `cutoff_of_peers, `waiting_boundary, `loop_inf] do
    unless roots.contains (`SSA.Pool.StageObservers ++ name) do
      throwError "Missing public theorem {name}"
  let mut forwarded : Nat := 0
  let mut seen : NameHashSet := {}
  for m in env.header.modules, data in env.header.moduleData do
    for c in data.constants do
      unless roots.contains c.name do continue
      if seen.contains c.name || env.getModuleIdxFor? c.name != env.getModuleIdx? m.module then
        throwError "Owner mismatch for {c.name} in {m.module}"
      seen := seen.insert c.name
      if api.isPrefixOf m.module && m.module.getString! == "Thms" && c.isTheorem &&
          (`SSA.Pool.StageObservers).isPrefixOf c.name then
        if c.name == `SSA.Pool.StageObservers.PeerStep.has_peer ||
            c.name == `SSA.Pool.StageObservers.noncollecting_withoutCollection then continue
        let proof := `SSA.Pool.StageObservers.Proofs ++ Name.mkSimple c.name.getString!
        let some impl := env.find? proof | throwError "Missing implementation of {c.name}"
        let some body := c.value? true | throwError "Missing proof body for {c.name}"
        unless roots.contains proof && impl.isTheorem && impl.type == c.type &&
            impl.levelParams == c.levelParams && body.getUsedConstants.contains proof do
          throwError "Implementation differs from header at {c.name}"
        forwarded := forwarded + 1
  unless forwarded == 22 do throwError "Expected 22 theorem forwarders, found {forwarded}"
  let mut todo := roots.toList.toArray
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut used : NameHashSet := {}
  while let some n := todo.back? do
    todo := todo.pop
    if used.contains n then continue
    used := used.insert n
    let some c := env.find? n | throwError "Missing {n}"
    if c.isUnsafe || c.isPartial || (c.isAxiom && !allowed.contains n) then
      throwError "Unexpected dependency {n}"
    todo := todo ++ c.type.getUsedConstants
    if let some body := c.value? (allowOpaque := true) then
      todo := todo ++ body.getUsedConstants
    match c with
    | .inductInfo i => todo := todo ++ i.all.toArray ++ i.ctors.toArray
    | .ctorInfo i => todo := todo.push i.induct
    | .recInfo r =>
      todo := todo ++ r.all.toArray
      for rule in r.rules do todo := (todo.push rule.ctor) ++ rule.rhs.getUsedConstants
    | _ => pure ()
  -- Some earlier modules carry identical generated constants. Reject
  -- conflicting copies of any dependency, even outside the topic.
  let mut found : NameHashSet := {}
  for m in env.header.modules, data in env.header.moduleData do
    for c in data.constants do
      unless used.contains c.name do continue
      unless env.find? c.name == some c do throwError "Conflicting {c.name} in {m.module}"
      found := found.insert c.name
  unless found.size == used.size do throwError "Missing dependency records"
  logInfo m!"{roots.size} unique roots, {forwarded} matching theorem signatures, \
    {used.size} declarations, axioms {allowed.filter used.contains}"
