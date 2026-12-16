module

public import Silmaril.SSA.Krishnaswami.Par.GhostAlongHeap.Thms
public import Silmaril.SSA.Krishnaswami.Seg.Res.Thms
public import Silmaril.SSA.Krishnaswami.Thread.DetCounterDiv.Thms
public import Silmaril.SSA.Krishnaswami599.Thread.UnitSeq.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.EraseEq.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.MetaStd.Thms
public import Silmaril.SSA.Krishnaswami9BA.Std.Example.Thms
public import Silmaril.SSA.Krishnaswami9BA.Std.FlipAx.Thms
public import Silmaril.SSA.Krishnaswami9BA.Std.LeTEq.Thms
public import Silmaril.SSA.Krishnaswami9BA.Std.MetaComm.Thms
public import Silmaril.SSA.Krishnaswami9BA.Std.MetaRewrite.Thms
public import Silmaril.SSA.Krishnaswami9BA.Std.UnitDeadlock.Thms
public import Silmaril.SSA.KrishnaswamiCAS.Cat.Types.Thms
public import Silmaril.SSA.KrishnaswamiCAS.Conc.EraseSound.Thms
public import Silmaril.SSA.KrishnaswamiCAS.Nom.Restriction.Thms
public import Silmaril.SSA.KrishnaswamiCAS.Thread.GhostStep.Thms
public import Silmaril.SSA.KrishnaswamiCAS.Thread.ThrF.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Nom.Option.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Par.GhostAlongTwo.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Std.EqPoolNoEff.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Thread.FlipRo.Thms
public import Silmaril.SSA.KrishnaswamiMessage.SC.Defs
public import Silmaril.SSA.KrishnaswamiProtocols.Conc.AssnLaws.Thms
public import Silmaril.SSA.KrishnaswamiProtocols.Sig.ThrSig.Thms
meta import Lean.Elab.Command

/-!
# Neel Krishnaswami’s SSA SC layer

This is the public import for `lean/SSA/SC.lean` in *ssa-v2* at
`a2ebf544f396e3308a97fe978015623e04822480`. See `docs/ssa/ssa-v2/krishnaswami-message.md`.
-/

-- Source spellings for existing constants. No instances are registered again.

namespace SSA.SC

export _root_.SSA.Ref (AxLab CUnitReg CtxEqAt LabRel PoolLeAt SegLeAt)

end SSA.SC

namespace SSA.SC.AxLab

export _root_.SSA.Ref.AxLab (none)

end SSA.SC.AxLab

namespace SSA.SC.CEffReg

export _root_.SSA.Ref.CEffReg9BA (unit unit_nb_of_ro)

end SSA.SC.CEffReg

namespace SSA.SC.CEqReg

export _root_.SSA.Ref.CEqReg9BA (unit_iff)

end SSA.SC.CEqReg

namespace SSA.SC.CUnitReg

export _root_.SSA.Ref.CUnitReg (out_det out_nb out_ro out_ro_one)

end SSA.SC.CUnitReg

namespace SSA.SC.CtxEqAt

export _root_.SSA.Ref.CtxEqAt (of_er_eeqv of_er_eq out_er symm trans)

end SSA.SC.CtxEqAt

namespace SSA.SC.EffAt

export _root_.SSA.Ref.EffAtD16 (unit_det unit_nb unit_ro)

end SSA.SC.EffAt

namespace SSA.SC.EndRel

export _root_.SSA.EndRel (not_inr_inl)

end SSA.SC.EndRel

namespace SSA.SC.LabRel

export _root_.SSA.Ref.LabRel (unique)

end SSA.SC.LabRel

namespace SSA.SC.Pool

export _root_.SSA.Pool (AtAcquire AtForkJoin Back Deadlock DetU InSeg NbFresh NbInv NbMid NbRel
  NbSafe NbU RoU Stage UnitP all_ends along_of_covers along_of_divAt along_of_ends along_of_infs
  along_poolSeg bigJoin_erase_fst covers_of_along divAt_of_along ends_of_along ends_or_div
  fitsAt_one fitsAt_oneRet_fst fitsAt_one_fst fits_pool infs_of_along nbU_bot nbU_ret nb_progress
  node_congr not_div_oneRet not_faults_init not_nbU_of_deadlock not_poolFault_init
  not_poolStep_init not_roU_of_deadlock not_step_oneRet one_rest_fst optTok_fst out_sched_bot
  out_sched_ret reach_keeps_bot reach_rename reach_ret reach_still_main replace_thread
  res_eq_of_exits roU_bot roU_ret safeD_acquire_release_ret safeD_newlock_destroy_ret
  safeD_thrF_exits start_pool still_step supports_acquireN supports_destroyN
  supports_newlock_destroy supports_releaseN tr_seg)

end SSA.SC.Pool

namespace SSA.SC.Pool.AtAcquire

export _root_.SSA.Pool.AtAcquire (intro)

end SSA.SC.Pool.AtAcquire

namespace SSA.SC.Pool.AtForkJoin

export _root_.SSA.Pool.AtForkJoin (intro)

end SSA.SC.Pool.AtForkJoin

namespace SSA.SC.Pool.Back

export _root_.SSA.Pool.Back (bot div inf move reach rec ret run step)

end SSA.SC.Pool.Back

namespace SSA.SC.Pool.Cfg

export _root_.SSA.Pool.Cfg (atEnd_congr mem_mids mids oneRet oneRet_part_fst one_dropThr_putOut
  one_hole one_part_fst one_setThr' stopPost_congr)

end SSA.SC.Pool.Cfg

namespace SSA.SC.Pool.DetU

export _root_.SSA.Pool.DetU (of_ends of_equivS of_piSafe out_eq)

end SSA.SC.Pool.DetU

namespace SSA.SC.Pool.Equiv

export _root_.SSA.Pool.EquivRev (agreeNom)

end SSA.SC.Pool.Equiv

namespace SSA.SC.Pool.EquivS

export _root_.SSA.Pool.EquivSRev (agreeNom detU_iff nbU_iff not_cut not_piSafe not_piSafe_acquire
  roU_iff unitP_iff)

end SSA.SC.Pool.EquivS

namespace SSA.SC.Pool.FitsAt

export _root_.SSA.Pool.FitsAt (fst_join)

end SSA.SC.Pool.FitsAt

namespace SSA.SC.Pool.InSeg

export _root_.SSA.Pool.InSeg (split)

end SSA.SC.Pool.InSeg

namespace SSA.SC.Pool.Le

export _root_.SSA.Pool.LeRev (refNom)

end SSA.SC.Pool.Le

namespace SSA.SC.Pool.LeS

export _root_.SSA.Pool.LeSRev (refNom)

end SSA.SC.Pool.LeS

namespace SSA.SC.Pool.NbFresh

export _root_.SSA.Pool.NbFresh (conseq mid mono)

end SSA.SC.Pool.NbFresh

namespace SSA.SC.Pool.NbInv

export _root_.SSA.Pool.NbInv (good ids mid mk pend reach rec restart start start_step tr)

end SSA.SC.Pool.NbInv

namespace SSA.SC.Pool.NbMid

export _root_.SSA.Pool.NbMid (at_node mono step)

end SSA.SC.Pool.NbMid

namespace SSA.SC.Pool.NbU

export _root_.SSA.Pool.NbU (of_piSafe of_shows out_nonempty)

end SSA.SC.Pool.NbU

namespace SSA.SC.Pool.RoU

export _root_.SSA.Pool.RoU (bind nbU of_equivS of_piSafe of_roSeg out_eq out_one safe)

end SSA.SC.Pool.RoU

namespace SSA.SC.Pool.ShowsLeS

export _root_.SSA.Pool.ShowsLeS (of_not_stopOk refNom)

end SSA.SC.Pool.ShowsLeS

namespace SSA.SC.Pool.Stage

export _root_.SSA.Pool.Stage (mem not_bot not_div reach step)

end SSA.SC.Pool.Stage

namespace SSA.SC.Pool.Step

export _root_.SSA.Pool.Step (keeps_bot keeps_main nb_class)

end SSA.SC.Pool.Step

namespace SSA.SC.PoolEqAt

export _root_.SSA.Ref.PoolEqAt9BA (unit_iff)

end SSA.SC.PoolEqAt

namespace SSA.SC.PoolLeAt

export _root_.SSA.Ref.PoolLeAt (choice le refl trans)

end SSA.SC.PoolLeAt

namespace SSA.SC.SegLeAt

export _root_.SSA.Ref.SegLeAt (teqAt_le)

end SSA.SC.SegLeAt

namespace SSA.SC.Std

export _root_.SSA.Std (ceqReg_acquire_release_le_std ceqReg_poolEq_iff_le ceqReg_poolEq_le_iff
  ceqReg_poolEq_le_iff' ceqReg_teqEq_le_iff choiceRules choiceRules_all den_exitL den_exitR dlChild
  dlChild_der dlEff dlEffC dlEff_has dlProg dlProg_deadlock dlProg_der dlProg_valid empR empR_assn
  empR_assn₁ empR_assn₂ exitL exitL_der exitL_le_teq exitR exitR_der flipEmp flipNot flipNot_lg
  flipNot_subst flipS halfE halfE_assn heldA_half lockE lockL lockLR lockLR_valid lockL_le_pool
  lockL_le_pool_not_teq lockL_not_le_teq lockL_valid ltyTop n1L n1L_der n1L_valid n1Pre n1Pre_sat
  n1R n1R_der n1R_valid n1Ty n1_eff n1_le n1_not_eff n1_not_effAt n1_unit n3 n3_not_nb n3_not_ro
  not_keepsEffAt_poolEq not_keepsEff_poolEq not_readOnly_flip rest2_wkG unit_acquireRelease_std
  unit_forkJoin_of_der unit_forkJoin_std unit_newlockDestroy_std val_flipNot)

end SSA.SC.Std

namespace SSA.SC.Std.CDerOn

export _root_.SSA.Std.CDerOn9BA (out_det_std out_nb_std out_ro_one_std out_ro_std unit_nb_of_ro_std
  unit_std)

end SSA.SC.Std.CDerOn

namespace SSA.SC.Std.CEq

export _root_.SSA.Std.CEq9BA (unit_iff_std)

end SSA.SC.Std.CEq

namespace SSA.SC.Std.CLe

export _root_.SSA.Std.CLe (poolLeAt_std poolLeAt_std_inner)

end SSA.SC.Std.CLe

namespace SSA.SC.TEqAt

export _root_.SSA.Ref.TEqAt9BA (of_le_newlock segLeAt segLeAt_of_le)

end SSA.SC.TEqAt

-- The versions of these declarations have different final name components.
-- Register each alias explicitly, rejecting conflicts before extending the environment.
open Lean in
run_cmd do
  let names : Array (Name × Name) := #[
    (`SSA.SC.Pool.equiv_thrF_iff, ``SSA.Pool.equiv_thrF_iffRev),
    (`SSA.SC.Std.agreeAt_flipNot, ``SSA.Std.agreeAt_flipNot9BA),
    (`SSA.SC.Std.arrBeta_left, ``SSA.Std.arrBeta_left9BA),
    (`SSA.SC.Std.arr_beta, ``SSA.Std.arr_beta9BA),
    (`SSA.SC.Std.arr_eta, ``SSA.Std.arr_eta9BA),
    (`SSA.SC.Std.arr_eta_inv, ``SSA.Std.arr_eta_inv9BA),
    (`SSA.SC.Std.cder_spawn, ``SSA.Std.cder_spawn9BA),
    (`SSA.SC.Std.cellF, ``SSA.Std.cellFD16),
    (`SSA.SC.Std.cellF_assn, ``SSA.Std.cellF_assnD16),
    (`SSA.SC.Std.child1, ``SSA.Std.child19BA),
    (`SSA.SC.Std.child1_der, ``SSA.Std.child1_der9BA),
    (`SSA.SC.Std.child2, ``SSA.Std.child29BA),
    (`SSA.SC.Std.child2_der, ``SSA.Std.child2_der9BA),
    (`SSA.SC.Std.den_flip', ``SSA.Std.den_flip'9BA),
    (`SSA.SC.Std.den_flipSwap, ``SSA.Std.den_flipSwap9BA),
    (`SSA.SC.Std.eff1, ``SSA.Std.eff19BA),
    (`SSA.SC.Std.eff1c, ``SSA.Std.eff1c9BA),
    (`SSA.SC.Std.eff2, ``SSA.Std.eff29BA),
    (`SSA.SC.Std.eff2c, ``SSA.Std.eff2c9BA),
    (`SSA.SC.Std.flipSwap, ``SSA.Std.flipSwap9BA),
    (`SSA.SC.Std.flipSwap_subst, ``SSA.Std.flipSwap_subst9BA),
    (`SSA.SC.Std.halfF, ``SSA.Std.halfFD16),
    (`SSA.SC.Std.halfF_assn, ``SSA.Std.halfF_assnD16),
    (`SSA.SC.Std.heldA_split, ``SSA.Std.heldA_split9BA),
    (`SSA.SC.Std.lockR, ``SSA.Std.lockRD16),
    (`SSA.SC.Std.lockR_assn, ``SSA.Std.lockR_assnD16),
    (`SSA.SC.Std.lockR_assn₁, ``SSA.Std.lockR_assn₁D16),
    (`SSA.SC.Std.lockR_assn₂, ``SSA.Std.lockR_assn₂D16),
    (`SSA.SC.Std.lockR_assn₃, ``SSA.Std.lockR_assn₃D16),
    (`SSA.SC.Std.lockR_assn₄, ``SSA.Std.lockR_assn₄D16),
    (`SSA.SC.Std.post1, ``SSA.Std.post1D16),
    (`SSA.SC.Std.post2, ``SSA.Std.post2D16),
    (`SSA.SC.Std.prod_eta, ``SSA.Std.prod_eta9BA),
    (`SSA.SC.Std.prod_eta_conv, ``SSA.Std.prod_eta_conv9BA),
    (`SSA.SC.Std.prog1, ``SSA.Std.prog19BA),
    (`SSA.SC.Std.prog1_der, ``SSA.Std.prog1_der9BA),
    (`SSA.SC.Std.prog1_returns, ``SSA.Std.prog1_returns9BA),
    (`SSA.SC.Std.prog1_run, ``SSA.Std.prog1_run9BA),
    (`SSA.SC.Std.prog1_total, ``SSA.Std.prog1_total9BA),
    (`SSA.SC.Std.prog2, ``SSA.Std.prog29BA),
    (`SSA.SC.Std.prog2_der, ``SSA.Std.prog2_der9BA),
    (`SSA.SC.Std.prog2_run, ``SSA.Std.prog2_run9BA),
    (`SSA.SC.Std.prog2_runs, ``SSA.Std.prog2_runs9BA),
    (`SSA.SC.Std.prog2_total, ``SSA.Std.prog2_total9BA),
    (`SSA.SC.Std.rest2, ``SSA.Std.rest29BA),
    (`SSA.SC.Std.rest2W, ``SSA.Std.rest2W9BA),
    (`SSA.SC.Std.rest2W_der, ``SSA.Std.rest2W_der9BA),
    (`SSA.SC.Std.rewrite_typing, ``SSA.Std.rewrite_typing9BA),
    (`SSA.SC.Std.rewrite_typing_at, ``SSA.Std.rewrite_typing_at9BA),
    (`SSA.SC.Std.run1, ``SSA.Std.run19BA),
    (`SSA.SC.Std.run2, ``SSA.Std.run29BA),
    (`SSA.SC.Std.sum_eta, ``SSA.Std.sum_eta9BA),
    (`SSA.SC.Std.sum_eta_conv, ``SSA.Std.sum_eta_conv9BA)]
  let mut env ← getEnv
  for (name, target) in names do
    if env.contains name || (getAliases env name false).any (· != target) then
      throwError "Conflicting alias {name} for {target}"
    env := addAlias (env.registerNamespace name.getPrefix) name target
  setEnv env
