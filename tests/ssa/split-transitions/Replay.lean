module

import Lean
import Lean.Replay
import Lean.Util.FoldConsts

/-! Silmaril's owner and kernel checks for Neel Krishnaswami's split forward
relation, both sets of proofs at f590ad4c, and clients of both editions. -/

open Lean
private def ns := `SSA.Vf590ad4c.SC.Pool
private def core := `KrishnaswamiSplitS3
private def transitions := `KrishnaswamiSplitTransitions
private def comparison := `Silmaril.SSA.KrishnaswamiSplitTransitions.Comparison.Thms
private def samples := `tests.ssa.«split-transitions»
private def bridges := [`FwdAt.previous, `FwdAt.iff_previous, `FwdMoveTo.previous]
private def clients := #[
  `tests.ssa.«free-shown».Cases, `tests.ssa.«free-shown».Clients,
  `tests.ssa.«split-s3».Cases, `tests.ssa.«split-s3».Clients,
  `tests.ssa.«forward-threads».Thread, `tests.ssa.«forward-threads».PrivateSlots,
  `tests.ssa.«forward-threads».Boundary, `tests.ssa.«forward-threads».Occupied,
  samples ++ `Clients, samples ++ `Return, samples ++ `Macro]

private def get (env : Environment) (n : Name) : IO ConstantInfo := do
  let some c := env.find? n | throw <| IO.userError s!"Missing {n}"
  return c

private def owners (env visible : Environment) (rows : Array String) : IO (NameMap Name) := do
  let mut expected : NameMap Name := {}
  for line in rows do
    let [topic, stem, key, tag] := line.splitOn "\t" | throw <| IO.userError line
    let k := topic.toName
    let header := `Silmaril.SSA ++ k ++ `Thread ++ stem.toName
    let n := key.toName
    unless [core, transitions].contains k && visible.contains n && ns.isPrefixOf n do
      throw <| IO.userError s!"Invalid export: {n}"
    if tag == "theorem" then
      let p := n.getPrefix ++ Name.mkSimple ("proof_" ++ n.getString!)
      let c ← get env n
      let v ← get env p
      unless c.isTheorem && v.isTheorem && !visible.contains p && c.levelParams == v.levelParams &&
          c.type == v.type && (c.value? true).map Expr.eta == some (mkConst p (v.levelParams.map Level.param)) do
        throw <| IO.userError s!"Wrong proof reference: {n}"
      expected := expected.insert n (header ++ `Thms)
      expected := expected.insert p (`Silmaril.Proofs.SSA ++ k ++ `Thread ++ stem.toName)
    else
      expected := expected.insert n (header ++ `Defs)
  unless rows.size == 259 && expected.toList.length == 354 do throw <| IO.userError "Incomplete inventory"
  for b in bridges do
    let n := ns ++ b
    unless visible.contains n && (← get env n).isTheorem do throw <| IO.userError s!"Missing comparison {n}"
    expected := expected.insert n comparison
  return expected

private def rootsOf (env : Environment) (expected : NameMap Name) : IO NameHashSet := do
  let mut roots : NameHashSet := {}
  for m in env.header.modules, data in env.header.moduleData do
    let header := [core, transitions].any fun k => (`Silmaril.SSA ++ k).isPrefixOf m.module
    let impl := [core, transitions].any fun k => (`Silmaril.Proofs.SSA ++ k).isPrefixOf m.module
    unless header || impl || clients.contains m.module do continue
    unless m.importAll && m.hasData do throw <| IO.userError s!"Missing bodies in {m.module}"
    for c in data.constants do
      if header && !c.name.isInternal && !(expected.find? c.name).isSome then
        throw <| IO.userError s!"Unlisted declaration {c.name}"
      roots := roots.insert c.name
  for (n, owner) in expected.toList do
    unless roots.contains n && env.getModuleIdxFor? n == env.getModuleIdx? owner do
      throw <| IO.userError s!"Wrong owner for {n}"
  for (owner, pref, names) in [
      (samples ++ `Clients, ns, [`conditionalTransitions, `excludesTwoOverlaps]),
      (samples ++ `Return, ns ++ `Combined, [`matchedReturn, `occupiedBoth, `repeatedStandIn, `oldStop]),
      (samples ++ `Macro, `SSA.SplitMacro, [`numeral, `numeralAt]),
      (`tests.ssa.«forward-threads».Occupied, `SSA.V3d458426.SC.Pool.ForwardClients, [`occupiedBoth]),
      (`tests.ssa.«split-s3».Cases, ns ++ `Tests, [`entryStrong, `fixedKey, `noWeak])] do
    for s in names do
      unless roots.toList.any (fun n => privateToUserName n == pref ++ s &&
          env.getModuleIdxFor? n == env.getModuleIdx? owner) do throw <| IO.userError s!"Missing client {s}"
  return roots

private abbrev Records := Std.HashMap Name ConstantInfo

private def check (order : Array Name) (rows : Array String) : IO Records := do
  let imports := order.map fun n => ({module := n} : Import)
  let visible ← importModules imports {} (level := .exported)
  let env ← importModules (imports ++ clients.map fun n => {module := n}) {} (level := .private)
  let roots ← rootsOf env (← owners env visible rows)
  let mut todo := roots.toList.toArray
  let mut all : Records := {}
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  while let some n := todo.back? do
    todo := todo.pop
    if all.contains n then continue
    let c ← get env n
    if c.isUnsafe || c.isPartial || (c.isAxiom && !allowed.contains n) then
      throw <| IO.userError s!"Disallowed dependency {n}"
    all := all.insert n c
    for d in c.getUsedConstantsAsSet do todo := todo.push d
    if let .inductInfo i := c then
      for d in i.all ++ i.ctors do todo := todo.push d
    if let .recInfo r := c then
      for d in r.all do todo := todo.push d
      for rule in r.rules do
        for d in rule.rhs.getUsedConstantsAsSet do todo := todo.push d
  let mut seen : NameHashSet := {}
  let mut repeats : NameHashSet := {}
  for data in env.header.moduleData do
    for c in data.constants do
      let some expected := all[c.name]? | continue
      unless expected == c do throw <| IO.userError s!"Conflicting records for {c.name}"
      if seen.contains c.name then
        -- Only identical, generated equations or congruences on imported parents may recur.
        let last := c.name.getString!
        let generated := last == "congr_simp" || ["eq_", "congr_eq_", "hcongr_"].any fun pre =>
          last.startsWith pre && (last.drop pre.length).toString.toNat?.isSome
        unless c.isTheorem && generated && env.contains c.name.getPrefix &&
            !roots.contains c.name.getPrefix && !ns.isPrefixOf c.name do
          throw <| IO.userError s!"Repeated {c.name}"
        repeats := repeats.insert c.name
      seen := seen.insert c.name
  unless all.size == seen.size do throw <| IO.userError "Missing owner"
  let checked ← (← mkEmptyEnvironment).toKernelEnv.replay all
  for n in roots.toList do
    unless (checked.find? n).isSome do throw <| IO.userError s!"Replay omitted {n}"
  IO.println s!"Replayed {roots.size} roots, {all.size} records, {repeats.size} identical generated repeats. \
    Axioms {allowed.filter all.contains}"
  return all

public def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let table :: others := args | throw <| IO.userError "Missing owner table"
  let order := others.toArray.map String.toName
  let rows ← IO.FS.lines table
  let forward ← check order rows
  let backward ← check order.reverse rows
  unless forward.size == backward.size do throw <| IO.userError "Import order changed the closure"
  for (n, c) in forward do
    unless backward[n]? == some c do throw <| IO.userError s!"Import order changed {n}"
