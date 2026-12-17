module

import Silmaril.SSA.RunCong.StandardAssembly.Thms
meta import Lean.Elab.Command
meta import Lean.Util.FoldConsts

/-! Check the public owner, the original judgment, and all proof dependencies. -/

open Lean

run_cmd do
  let root := `Silmaril.SSA.RunCong.StandardAssembly.Thms
  let name := `SSA.SC.Std.satOrder_std_single
  let target ← Elab.Command.liftCoreM <|
    realizeGlobalConstNoOverload (mkIdent `SSA.Designated.SC.Std.satOrder_std_single)
  let env ← importModules #[{module := root}] {} (level := .private)
  let some c := env.find? name | throwError "Missing {name}"
  unless target == name && env.getModuleIdxFor? name == env.getModuleIdx? root do
    throwError "Wrong owner of {name}"
  for dep in [`SSA.SC.EqSemRuns.SatOrder, `SSA.SC.Std.satOrder_std_ofTrees,
      `SSA.RunForkOrder.stdForkLaws, `SSA.SC.Std.poolRoLawsTrees_std, `SSA.SC.Std.roEndsTot_std] do
    unless c.getUsedConstantsAsSet.contains dep do throwError "Expected {dep}"
  let mut todo := #[name]
  let mut seen : NameHashSet := {}
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  while let some n := todo.back? do
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some info := env.find? n | throwError "Missing {n}"
    if info.isAxiom && !allowed.contains n then throwError "Unexpected axiom {n}"
    if (`SSA.V3e4adae).isPrefixOf n || (`SSA.V4b3f8f5b).isPrefixOf n then
      throwError "Unexpected dependency on {n}"
    for dep in info.getUsedConstantsAsSet do todo := todo.push dep
  logInfo m!"Checked {name}. Transitive axioms {allowed.filter seen.contains}"
