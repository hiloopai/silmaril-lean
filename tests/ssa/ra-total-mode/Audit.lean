module

import Silmaril.SSA.KrishnaswamiTotalMode.RA.Thms
import Lean
import Lean.Util.FoldConsts

/-!
Silmaril checks for [Neel Krishnaswami](../../../NOTICES/KrishnaswamiSSA/README.md)'s
RA switch. See the [guide](../../../docs/ssa/ssa-v2/krishnaswami-ra-total-mode.md)
for the public import and the command to build the independent Client module.
-/

open Lean

-- Each spelling resolves to the original kernel constant.
run_cmd do
  let env ← getEnv
  let groups := [
    (`V63e9a0d7, [`Ref.raRuns, `Ref.raSectRuns, `Ref.raRuns_validAt_iff, `Ref.raPart_validAt_runs,
      `Ref.raRuns_sub_leRet, `Ref.raRunsSafetyPart, `Ref.raRunsSafety, `Ref.raRuns_validReg_sc,
      `Ref.raRuns_validLab_sc, `Ref.raRuns_roInvAtR, `Ref.raTot_roInvAtR]),
    (`Vff77e904, [`Ref.raRunsSafety_safeIn_iff, `Ref.raRunsSafety_toRuns, `Ref.CJudg.semIn_raRuns]),
    (`Vccc6d3b1, [`Ref.scRuns_validRuns_exit, `Ref.scRuns_run_triple_ra, `Ref.raRuns_run_triple_ra,
      `Ref.scRuns_exits_frame_ra]),
    (`Va743ddf4, [`Ref.CDerOn.run_triple_ra, `Ref.CDerOn.run_tripleTotal_ra, `RAV.run_triple_std,
      `RAV.run_tripleTotal_std, `RAV.run_triple_std_ofLaws]),
    (`V48b69ab8, [`RAV.run_triple_std_noUnif])]
  let mut targets : NameHashSet := {}
  for (version, names) in groups do
    for n in names do
      let spelling := `SSA.TotalMode ++ n
      let owner := `SSA ++ version ++ n
      unless !env.contains spelling && env.contains owner && getAliases env spelling false == [owner] do
        throwError "Invalid public export {spelling}"
      targets := targets.insert owner
  let mut found : NameHashSet := {}
  for data in env.header.moduleData do
    for n in data.constNames do
      if targets.contains n then
        if found.contains n then throwError "Repeated owner of {n}"
        found := found.insert n
  unless found.size == 24 do throwError "Incomplete RA exports"

private def api := `Silmaril.SSA.KrishnaswamiTotalMode.RA
private def impl := `Silmaril.Proofs.SSA.KrishnaswamiTotalMode.RA.Judg
private def defs := [`Ref.raTotCl, `Ref.raSectTotCl, `Ref.raTotCl_validAt_iff, `Ref.raTotClSafety,
  `Ref.raRunsTotClSafety, `Ref.raTotCl_validReg_sc, `Ref.raTotCl_validLab_sc]
private def bridges := [`Ref.raRunsTotClSafety_safeIn_iff, `Ref.CJudg.semIn_raRunsTotCl,
  `Ref.raRunsTotClSafety_toRunsPart, `Ref.raTotCl_safeT]
private def level := [
  (`Ref.CDerOn.sound_ra_lvl, `SSA.V8360033b.Ref.CDerOn.sound_ra),
  (`RAV.sound_ra_std_ofLaws_lvl, `SSA.Va743ddf4.RAV.sound_ra_std_ofLaws),
  (`RAV.sound_ra_std_lvl, `SSA.Va743ddf4.RAV.sound_ra_std)]

private def info (env : Environment) (n : Name) : IO ConstantInfo := do
  let some c := env.find? n | throw <| IO.userError s!"Missing {n}"
  return c

private def forward (env : Environment) (a b : Name) : IO Unit := do
  let x ← info env a
  let y ← info env b
  unless x.isTheorem && y.isTheorem && x.type == y.type &&
      (x.value? true).map Expr.eta == some (mkConst b (x.levelParams.map mkLevelParam)) do
    throw <| IO.userError s!"{a} must forward to {b} at the same type"

private def owners (env : Environment) : IO Unit := do
  let view ← importModules #[{module := api ++ `Thms}] {} (level := .exported)
  let names := defs ++ bridges ++ [`Ref.CDerOn.sound_ra, `RAV.sound_ra_std] ++ level.map Prod.fst
  let mut expected : Std.HashMap Name Name := {}
  for row in ← IO.FS.lines "docs/ssa/ssa-v2/ra-total-mode-names.tsv" do
    let [s, t] := row.splitOn "\t" | throw <| IO.userError "Malformed overlay"
    let n := s.toName.replacePrefix `SSA Name.anonymous
    unless names.contains n && s.toName == `SSA ++ n && t.toName == `SSA.TotalMode ++ n &&
        view.contains t.toName && !expected.contains t.toName do
      throw <| IO.userError s!"Bad overlay entry for {s}"
    expected := expected.insert t.toName (api ++ if defs.contains n then `Defs else `Thms)
  unless expected.size == names.length do throw <| IO.userError "Incomplete RA overlay"
  for n in bridges do
    let p := n.replacePrefix `Ref `SSA.TotalMode.Ref.Proofs
    if view.contains p then throw <| IO.userError s!"Exported internal proof {p}"
    expected := expected.insert p impl
    forward env (`SSA.TotalMode ++ n) p
  for (n, old) in level do forward env (`SSA.TotalMode ++ n) old
  let mut seen : NameHashSet := {}
  for m in env.header.modules, data in env.header.moduleData do
    for c in data.constants do
      if let some owner := expected[c.name]? then
        unless m.module == owner && !seen.contains c.name do
          throw <| IO.userError s!"Wrong or repeated owner of {c.name}"
        seen := seen.insert c.name
  unless seen.size == expected.size do throw <| IO.userError "Missing RA owner"
  IO.println "Checked 24 exports, 16 public owners, four hidden proofs and three level renames."

-- Seed the traversal with the particular historical headers supplying exports as well.
private def reused := [
  `Silmaril.SSA.KrishnaswamiRAErasedRuns.RA.SafetyRunsErase.Defs,
  `Silmaril.SSA.KrishnaswamiStep2.RA.SafetyRunsErase.Thms,
  `Silmaril.SSA.KrishnaswamiRAEndRuns.RA.AdequacyRuns.Thms,
  `Silmaril.SSA.KrishnaswamiEqEffect.RA.AdequacyRuns.Thms,
  `Silmaril.SSA.KrishnaswamiNoUnifEnds.RA.AdequacyRuns.Thms]

private def audit (env : Environment) : IO Unit := do
  let mut todo := #[]
  let mut composed := false
  let mut localCount := 0
  for m in env.header.modules, data in env.header.moduleData do
    let own := m.module == `Client || api.isPrefixOf m.module || m.module == impl
    unless own || reused.contains m.module do continue
    unless m.hasData && m.importAll && data.isModule do throw <| IO.userError s!"Missing {m.module}"
    if own then localCount := localCount + data.constants.size
    for c in data.constants do
      todo := todo.push c.name
      if privateToUserName c.name == `SSA.RATotalModeClient.closedNative then
        let deps := c.getUsedConstantsAsSet
        composed := deps.contains `SSA.TotalMode.RAV.sound_ra_std &&
          deps.contains `SSA.NativeRATotal.closed_cl && deps.contains `SSA.Designated.SC.Std.not_blocked
  unless composed do throw <| IO.userError "Missing native adequacy composition"
  let roots := todo.size
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut seen : NameHashSet := {}
  while let some n := todo.back? do
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let c ← info env n
    if c.isAxiom && !allowed.contains n then throw <| IO.userError s!"Unapproved axiom {n}"
    for dep in c.getUsedConstantsAsSet do
      unless seen.contains dep do todo := todo.push dep
  IO.println s!"Audited {localCount} local and {roots - localCount} historical constants."
  IO.println s!"{seen.size} constants transitively. Axioms {allowed.filter seen.contains}."

public def main : IO Unit := do
  initSearchPath (← findSysroot)
  let author ← importModules #[{module := api ++ `Thms}] {} (level := .private)
  if (author.getModuleIdx? `Silmaril.SSA.NativeRATotal.Thms).isSome then
    throw <| IO.userError "Independent adequacy leaked into the author import"
  let env ← importModules #[{module := `Client}] {} (level := .private)
  owners env
  audit env
