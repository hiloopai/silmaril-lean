module

import Silmaril.SSA.KrishnaswamiForkRuns.Thms
import Silmaril.SSA.RunCong.StandardLaws.Thms
meta import Lean.Elab.Command
meta import Lean.Util.FoldConsts

/-! Check the 57 declarations of Neel Krishnaswami’s concurrent and standard increment.
The independent agreement predicate and all earlier statements must still be available. -/

open Lean

run_cmd do
  let env ← getEnv
  let rows ← IO.FS.lines "docs/ssa/ssa-v2/fork-assembly-names.tsv"
  unless rows.size == 58 do throwError "Expected 57 declarations"
  let mut seen : NameHashSet := {}
  for row in rows[1:] do
    let [src, dst, change, file] := row.splitOn "\t" | throwError "Malformed name table"
    let original := src.toName
    let n := dst.toName
    let topic := file.toName.replacePrefix `SSA.SC `Silmaril.SSA.KrishnaswamiForkRuns
    let kind := if [`SSA.Machine.FaultsNow, `SSA.SC.AgreeAtRuns].contains n then `Defs else `Thms
    let owner := (env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i.toNat]!
    let info ← getConstInfo n
    unless owner == some (topic ++ kind) && !seen.contains n do
      throwError "Wrong owner or repeated declaration {n}"
    seen := seen.insert n
    match change with
    | "added" =>
      let spelling := original.replacePrefix `SSA.Machine.SafeD `SSA.Machine.SafeDRev
      let target ← Elab.Command.liftCoreM <| realizeGlobalConstNoOverload (mkIdent spelling)
      unless target == n do throwError "Wrong alias for {spelling}"
    | "reproved" =>
      let historical := if [`SSA.SC.AgreeAtAll.poolEqAtRuns, `SSA.Ref.poolEqAtRuns_observe].contains
          original then original else original.replacePrefix `SSA `SSA.Designated
      let prev ← getConstInfo historical
      unless n == original.replacePrefix `SSA `SSA.Ve04d168e &&
          info.levelParams == prev.levelParams && info.type == prev.type do
        throwError "Changed signature for {historical}"
    | _ => throwError "Unknown change for {n}"
  let old ← getConstInfo `SSA.Designated.SC.AgreeAtRuns
  unless env.getModuleIdxFor? old.name == env.getModuleIdx? `Silmaril.SSA.RunCong.Choice.Defs do
    throwError "Independent agreement predicate shadowed"
  for (thm, pred) in [
      (`SSA.V4b3f8f5b.SC.Std.satOrder_std_laws, `SSA.V4b3f8f5b.SC.EqSemRuns.SatOrder),
      (`SSA.V4b3f8f5b.Ref.effR_forkJoin_runs, `SSA.V4b3f8f5b.SC.CEffRegR),
      (`SSA.V4b3f8f5b.SC.Std.effR_forkJoin_of_der_runs, `SSA.V4b3f8f5b.SC.CEffRegR)] do
    unless (← getConstInfo thm).type.getUsedConstantsAsSet.contains pred do
      throwError "Wrong judgment at {thm}"
