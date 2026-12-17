module

import all RAOwners

/-!
Independent Silmaril checks of [Neel Krishnaswami](../../../NOTICES/KrishnaswamiSSA/README.md)'s
RA results after the total read-only rule. See the
[guide](../../../docs/ssa/ssa-v2/krishnaswami-ro-tot-ra.md).
-/

open Lean RAOwners

public def main : IO Unit := do
  let v := `SSA.V029ee33c
  let r := v ++ `Ref
  let a := v ++ `RAV
  let renamed := `SSA.RAV.run_triple_std_ofLaws_lvl
  let translate := fun n : Name => n.replacePrefix `SSA (if n == renamed then `SSA.V8d3c3398 else v)
  let env ← audit `Silmaril.SSA.KrishnaswamiRoTot.RA `Silmaril.Proofs.SSA.KrishnaswamiRoTot.RA
    "docs/ssa/ssa-v2/ro-tot-ra-names.tsv" 62 translate [a ++ `run_triple_std_ofLaws]
  forward env (translate renamed) (a ++ `run_triple_std_ofLaws)
  uses env (r ++ `CDerOn.sound_ra_lvl) [r ++ `CDerOn.toPrevious]
  uses env (a ++ `sound_ra_std_lvl) [r ++ `CDerOn.toPrevious]
  forward env (a ++ `Atomic.casOnce_der) (a ++ `Atomic.proof_casOnce_der)
  uses env (a ++ `Atomic.proof_casOnce_der) [r ++ `CDerOn.ofPrevious]
  for n in [`Atomic.casOnce_run, `Atomic.casOnce_er_run] do
    uses env (a ++ n) [a ++ `Atomic.casOnce_der, r ++ `CRule.noRo_noRoInv]
  uses env (a ++ `Atomic.casOnce_returns) [a ++ `Atomic.casOnce_run]
  uses env (a ++ `Atomic.casOnce_er_returns) [a ++ `Atomic.casOnce_er_run]
  uses env (a ++ `Atomic.CDerOn.reg_valid_stage) [r ++ `CDerOn.reg_validIn]
  uses env (a ++ `Atomic.CDerOn.lab_valid_stage) [r ++ `CDerOn.lab_validIn]
  for n in [`Ref.CDerOn.sound_ra_seg, `Ref.CDerOn.sound_ra_runsSeg, `Ref.CDerOn.rsafe_ty_runsSeg,
      `Ref.CDerOn.sound_ra_byThread, `Ref.CDerOn.rsafe_ty_byThread, `Ref.CDerOn.exits_frame_ra_seg,
      `Ref.CDerOn.outR_er_ra, `RAV.outR_er_std, `RAV.outR_er_mach_std, `RAV.outR_er_stage] do
    forward env (v ++ n) (Name.str (v ++ n.getPrefix) ("proof_" ++ n.getString!))
  forward env (r ++ `CDerOn.sound_ra) (r ++ `Proofs.CDerOn.sound_ra)
  uses env (r ++ `raTotCl_roInvTotAtR) [r ++ `scTotCl_roInvTotAtR, `SSA.V933cfb5a.Ref.raTotCl_validReg_sc]
  uses env (r ++ `Proofs.CDerOn.sound_ra) [r ++ `CDerOn.soundIn, r ++ `raTotCl_roInvTotAtR]
  uses env (a ++ `sound_ra_std) [v ++ `SC.Std.CDerOn.sound_std]
  for n in [`CDerOn.run_triple_ra, `CDerOn.run_tripleTotal_ra] do
    uses env (r ++ n) [r ++ `CDerOn.sound_ra]
  for n in [`run_triple_std, `run_tripleTotal_std] do
    uses env (a ++ n) [a ++ `sound_ra_std]
  uses env (a ++ `run_triple_std) [`SSA.Vccc6d3b1.Ref.raRuns_run_triple_ra]
  uses env (a ++ `run_tripleTotal_std) [`SSA.V933cfb5a.Ref.raTotCl_run_tripleTotal_ra]
  IO.println "Checked the proof forwards and the guarded, level and atomic proof paths."
