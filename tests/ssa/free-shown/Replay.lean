module

import Lean
import Lean.Replay
import Lean.Util.FoldConsts

/-! Check the public owners and proof references of Neel Krishnaswami's
e2a996fe edition. Replay all local declarations, including generated and
private helpers, together with their transitive dependencies. -/

open Lean

private def api := `Silmaril.SSA.KrishnaswamiFreeShown
private def proofs := `Silmaril.Proofs.SSA.KrishnaswamiFreeShown
private def ns := `SSA.Ve2a996fe.SC.Pool
private def cases := `tests.ssa.«free-shown».Cases
private def clients := `tests.ssa.«free-shown».Clients

private def const (env : Environment) (n : Name) : IO ConstantInfo := do
  let some c := env.find? n | throw <| IO.userError s!"Missing {n}"
  return c

private def owners (env visible : Environment) (table : String) : IO (NameMap Name) := do
  let mut expected : NameMap Name := {}
  let mut forwards := 0
  for row in ← IO.FS.lines table do
    let [stem, key, tag] := row.splitOn "\t" | throw <| IO.userError row
    let n := key.toName.replacePrefix `SSA.SC.Pool ns
    let header := api ++ `Thread ++ stem.toName
    unless visible.contains n do throw <| IO.userError s!"Not exported: {n}"
    if tag == "theorem" then
      let p := n.getPrefix ++ Name.mkSimple ("proof_" ++ n.getString!)
      let c ← const env n
      let v ← const env p
      unless c.isTheorem && v.isTheorem && !visible.contains p && c.levelParams == v.levelParams &&
          c.type == v.type && (c.value? true).map Expr.eta == some (mkConst p (v.levelParams.map Level.param)) do
        throw <| IO.userError s!"Wrong proof reference: {n}"
      expected := expected.insert n (header ++ `Thms)
      expected := expected.insert p (proofs ++ `Thread ++ stem.toName)
      forwards := forwards + 1
    else
      expected := expected.insert n (header ++ `Defs)
  unless forwards == 97 && expected.toList.length == 358 do throw <| IO.userError "Incomplete inventory"
  return expected

private def check (order : Array Name) (table : String) : IO Unit := do
  let imports := order.map fun n => ({module := n} : Import)
  let env ← importModules (imports ++ #[{module := cases}, {module := clients}]) {} (level := .private)
  let expected ← owners env (← importModules imports {} (level := .exported)) table
  let mut roots : NameHashSet := {}
  for m in env.header.modules, data in env.header.moduleData do
    unless api.isPrefixOf m.module || proofs.isPrefixOf m.module || [cases, clients].contains m.module do continue
    unless m.importAll && m.hasData do throw <| IO.userError s!"Missing bodies in {m.module}"
    for c in data.constants do
      if ns.isPrefixOf c.name && !c.name.isInternal && api.isPrefixOf m.module &&
          !(expected.find? c.name).isSome then
        throw <| IO.userError s!"Unlisted {c.name}"
      roots := roots.insert c.name
  for (n, owner) in expected.toList do
    unless roots.contains n && env.getModuleIdxFor? n == env.getModuleIdx? owner do
      throw <| IO.userError s!"Wrong owner for {n}"
  for (s, owner) in [(`Cases.freeCopy, cases), (`Cases.heldCopy, cases), (`Cases.privateKey, cases),
      (`Cases.absent, cases), (`Cases.different, cases), (`Clients.standardBackward, clients), (`Clients.movesOfTwo, clients)] do
    unless roots.toList.any (fun n => privateToUserName n == ns ++ s &&
        env.getModuleIdxFor? n == env.getModuleIdx? owner) do throw <| IO.userError s!"Missing client {s}"
  let mut todo := roots.toList.toArray
  let mut all : Std.HashMap Name ConstantInfo := {}
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  while let some n := todo.back? do
    todo := todo.pop
    if all.contains n then continue
    let some c := env.find? n | throw <| IO.userError s!"Missing {n}"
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
  for m in env.header.modules, data in env.header.moduleData do
    for c in data.constants do
      let some expected := all[c.name]? | continue
      unless expected == c do throw <| IO.userError s!"Conflicting records for {c.name}"
      unless env.getModuleIdxFor? c.name == env.getModuleIdx? m.module do
        -- Lean can regenerate identical match congruences and equations.
        let last := c.name.getString!
        let generated := last == "congr_simp" || ["eq_", "congr_eq_", "hcongr_"].any fun pre =>
          last.startsWith pre && (last.drop pre.length).toString.toNat?.isSome
        unless c.isTheorem && generated do throw <| IO.userError s!"Repeated {c.name}"
  for n in [`SSA.V2a3fbcd1.SC.Pool.LzSt.shown, `SSA.Ve2a996fe.SC.Pool.LzSt.shown,
      `SSA.V292a0645.SC.Pool.BackHyp, `SSA.V710257e1.SC.Pool.LzBackT, `SSA.Vc314fd3e.SC.Pool.FwdHyp,
      `SSA.V4e6bef02.SC.Pool.fwdCont_back_empty] do
    unless all.contains n do throw <| IO.userError s!"Missing dependency {n}"
  let checked ← (← mkEmptyEnvironment).toKernelEnv.replay all
  for n in roots.toList do
    unless (checked.find? n).isSome do throw <| IO.userError s!"Replay omitted {n}"
  IO.println s!"Replayed {roots.size} roots and {all.size} constants. Axioms {allowed.filter all.contains}"

public def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let table :: others := args | throw <| IO.userError "Missing owner table"
  let order := others.toArray.map String.toName ++ #[api ++ `Thms]
  check order table
  check order.reverse table
