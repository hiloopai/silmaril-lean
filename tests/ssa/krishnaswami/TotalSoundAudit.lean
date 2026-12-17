module

import Lean
import Lean.Util.FoldConsts

/-!
Check the names and proof dependencies of Neel Krishnaswami's P6 increment.
Run alongside [ClosureAudit](ClosureAudit.lean) for the transitive axiom check.
-/

open Lean

private def root := `Silmaril.SSA.KrishnaswamiTotalSound
private def api := `SSA.Vaa55df56

/-- Check each exact override and the constructor and projections mapped by prefix. -/
private def owners (env : Environment) : IO Unit := do
  let mut wanted : NameHashSet := {}
  for line in ← IO.FS.lines "tests/ssa/total-sound/names.tsv" do
    let [source, dest] := line.splitOn "\t" | throw <| IO.userError "Invalid name row"
    let n := dest.toName
    unless (`SSA).isPrefixOf source.toName && source.toName.replacePrefix `SSA api == n &&
        !wanted.contains n do throw <| IO.userError s!"Invalid mapping to {n}"
    wanted := wanted.insert n
  unless wanted.size == 29 do throw <| IO.userError "Expected 29 explicit overrides"
  for k in [`mk, `discard, `forkFirst, `forkPast] do
    wanted := wanted.insert (api ++ `Ref.PoolTotLaws ++ k)
  let mut seen : NameHashSet := {}
  for m in env.header.modules, data in env.header.moduleData do
    for c in data.constants do
      unless wanted.contains c.name do continue
      unless root.isPrefixOf m.module && (env.find? c.name).isSome && !seen.contains c.name do
        throw <| IO.userError s!"Invalid public owner for {c.name} in {m.module}"
      seen := seen.insert c.name
  unless seen.size == 33 do throw <| IO.userError s!"Expected 33 public names, found {seen.size}"
  IO.println "All 33 names have unique public owners."

/-- Inspect the implementation before hiding it behind the theorem header. -/
private def uses (env : Environment) (n : Name) (deps : List Name) : IO Unit := do
  let some c := env.find? n | throw <| IO.userError s!"Missing {n}"
  let some proof := c.value? true | throw <| IO.userError s!"Missing proof of {n}"
  let names := proof.getUsedConstants
  for dep in deps do
    unless names.contains dep do throw <| IO.userError s!"Missing dependency {dep} in {n}"

private def bodies (env : Environment) : IO Unit := do
  let impl := api ++ `Proofs
  for n in [`SC.Pool.detConvStart, `Ref.CDerOn.soundIn_totCl, `SC.EqSemRuns.pool_detSoundOrderIn_totCl,
      `Ref.poolTotLaws_totCl, `SC.Std.CDerOn.sound_std_totCl] do
    uses env (api ++ n) [impl ++ n]
  uses env (impl ++ `SC.Pool.detConvStart) [api ++ `SC.Pool.DetThru.conv]
  uses env (impl ++ `Ref.CDerOn.soundIn_totCl) [`SSA.V8360033b.Ref.CDerOn.soundIn]
  uses env (impl ++ `SC.EqSemRuns.pool_detSoundOrderIn_totCl)
    [api ++ `SC.Pool.detConvStart, `SSA.SC.Pool.TotCl.not_divAt]
  uses env (impl ++ `Ref.poolTotLaws_totCl)
    [`SSA.SC.Pool.TotCl.ends_of_ro, api ++ `Ref.poolLawRuns_forkFirst_ends,
      api ++ `Ref.poolLawRuns_forkPast_ends]
  uses env (impl ++ `SC.Std.CDerOn.sound_std_totCl)
    [api ++ `Ref.CDerOn.soundIn_totCl, impl ++ `SC.Std.detSoundOrderIn_totCl_std,
      impl ++ `SC.Std.satOrderIn_totCl_std]
  IO.println "Checked the fitting-start, fork, discard and joint induction dependencies."

public def main : IO Unit := do
  initSearchPath (← findSysroot)
  let imports := #[{ module := root ++ `Thms : Import }]
  owners (← importModules imports {} (level := .exported))
  bodies (← importModules imports {} (level := .private))
