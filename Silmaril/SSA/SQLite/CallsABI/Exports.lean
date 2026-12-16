module

public meta import Lean.Elab.Command
public meta import Lean.Meta.Eqns

/-! Name resolution for the SQLite call headers. -/

open Lean Elab Command in
/-- Export one public header under the SQLite namespace, including its
constructors, recursors, projections and derived instances. As with
`export`, both spellings resolve to one kernel constant. -/
public meta def Silmaril.SSA.SQLite.CallsABI.exportModule (src : Name) : CommandElabM Unit := do
  let root := `Silmaril.SSA.CallsABI
  let env ← getEnv
  let some idx := env.getModuleIdx? src | throwError "Missing import {src}"
  unless root.isPrefixOf src && env.header.modules[idx.toNat]!.isExported do
    throwError "Expected a public CallsABI import, got {src}"
  let mut names := #[]
  for n in env.header.moduleData[idx.toNat]!.constNames do
    unless root.isPrefixOf n && (env.setExporting true).contains n do continue
    names := names.push n
    -- Lean generates equations and functional induction principles on demand.
    -- Realize equations at their canonical names here. In a plain import
    -- they would otherwise be generated with a private prefix.
    unless !n.isInternalDetail && env.isSafeDefinition n do continue
    if isReservedName env (n ++ `eq_1) then
      let eqns ← liftTermElabM <| Meta.getEqnsFor? n
      names := names ++ eqns.getD #[]
      for suffix in [`eq_def, `eq_unfold] do
        let name := n ++ suffix
        let _ ← liftCoreM <| realizeGlobalConstNoOverloadCore name
        names := names.push name
    for suffix in [`induct, `induct_unfolding, `fun_cases, `fun_cases_unfolding] do
      let name := n ++ suffix
      if isReservedName env name then names := names.push name
  let mut env ← getEnv
  for n in names do
    let a := n.replacePrefix root `Silmaril.SSA.SQLite.CallsABI
    if getAliases env a false == [n] then continue
    if env.contains a || !(getAliases env a false).isEmpty then
      throwError "Conflicting call interface names {a} and {n}"
    env := addAlias (env.registerNamespace a.getPrefix) a n
  setEnv env
