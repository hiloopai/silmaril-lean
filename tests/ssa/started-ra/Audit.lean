module

import all RAOwners

/-!
Independent Silmaril checks of [Neel Krishnaswami](../../../NOTICES/KrishnaswamiSSA/README.md)'s
guarded RA proof and the separate level interpretation. See the
[guide](../../../docs/ssa/ssa-v2/krishnaswami-started-ra.md).
-/

open Lean RAOwners

public def main : IO Unit := do
  let v := `SSA.V933cfb5a
  let r := v ++ `Ref
  let a := v ++ `RAV
  let env ← audit `Silmaril.SSA.KrishnaswamiStartedRA `Silmaril.Proofs.SSA.KrishnaswamiStartedRA
    "docs/ssa/ssa-v2/started-ra-names.tsv" 21 (fun n => n.replacePrefix `SSA v)
  for n in [`scTotCl_validRuns_exit, `raRunsTotClSafety_toRunsPart, `raTotCl_safeT, `CDerOn.sound_ra,
      `raRunsTotClSafety_safeIn_iff, `CJudg.semIn_raRunsTotCl] do
    forward env (r ++ n) (r ++ `Proofs ++ n)
  forward env (a ++ `validRuns_poolTripleTotalV) (a ++ `Proofs.validRuns_poolTripleTotalV)
  forward env (r ++ `CDerOn.run_tripleTotal_ra_lvl) `SSA.Va743ddf4.Ref.CDerOn.run_tripleTotal_ra
  forward env (a ++ `run_tripleTotal_std_lvl) `SSA.Va743ddf4.RAV.run_tripleTotal_std
  uses env (r ++ `raTotCl) [`SSA.V5f8fd950.Ref.scTotCl]
  uses env (r ++ `Proofs.CDerOn.sound_ra) [`SSA.V8360033b.Ref.CDerOn.soundIn]
  uses env (a ++ `Proofs.validRuns_poolTripleTotalV)
    [`SSA.RAV.validRuns_poolTripleV, `SSA.RAV.validRuns_not_rfaults, `SSA.RAV.Over.poolTripleTotal_of_tripleTotal9BA]
  uses env (r ++ `scTotCl_run_tripleTotal_ra)
    [r ++ `scTotCl_validRuns_exit, `SSA.V5f8fd950.Ref.scTotCl_run_tripleTotal, a ++ `validRuns_poolTripleTotalV]
  uses env (r ++ `raTotCl_run_tripleTotal_ra) [r ++ `raTotCl_validReg_sc, r ++ `scTotCl_run_tripleTotal_ra]
  uses env (r ++ `CDerOn.run_tripleTotal_ra) [r ++ `CDerOn.sound_ra, r ++ `raTotCl_run_tripleTotal_ra]
  uses env (a ++ `sound_ra_std) [v ++ `SC.Std.CDerOn.sound_std, r ++ `CJudg.semIn_raRunsTotCl]
  uses env (a ++ `run_tripleTotal_std) [a ++ `sound_ra_std, r ++ `raTotCl_run_tripleTotal_ra]
  IO.println "Checked the proof paths of the guarded theorems and both level forwards."
