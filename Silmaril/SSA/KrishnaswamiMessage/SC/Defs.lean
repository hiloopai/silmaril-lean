module

public import Silmaril.SSA.Krishnaswami9BA.Conc.Closed.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.ErasePool.Thms
public import Silmaril.SSA.Krishnaswami9BA.Std.EqPoolThr.Thms
public import Silmaril.SSA.KrishnaswamiCAS.Conc.EffGens.Thms
public import Silmaril.SSA.KrishnaswamiCAS.Conc.EqLawSat.Thms
public import Silmaril.SSA.KrishnaswamiCAS.Conc.JudgSem.Thms
public import Silmaril.SSA.KrishnaswamiCAS.Thread.PoolFaultsIn.Thms
public import Silmaril.SSA.KrishnaswamiCAS.Thread.SafeD.Thms
meta import Lean.Elab.Command

/-!
# Neel Krishnaswami’s SSA SC names shared with RA

Both `lean/SSA/SC.lean` and `lean/SSA/RA.lean` use these SC declarations in *ssa-v2* at
`a2ebf544f396e3308a97fe978015623e04822480`. See `docs/ssa/ssa-v2/krishnaswami-message.md`.
-/

-- Source spellings for existing constants. No instances are registered again.

namespace SSA.SC

export _root_.SSA (EndBisim EndMode EndRel Gives NodeRel PErases)

export _root_.SSA.Ref (SafeP SafePT Three)

end SSA.SC

namespace SSA.SC.AgreeAt

export _root_.SSA.Ref.AgreeAt9BA (poolEqAt teqAt)

end SSA.SC.AgreeAt

namespace SSA.SC.CEffLab

export _root_.SSA.Ref.CEffLab9BA (ex fix fixTotal frame fst lam meet narrow of_eq pair slet snd
  stoup sub then_ top)

end SSA.SC.CEffLab

namespace SSA.SC.CEffReg

export _root_.SSA.Ref.CEffReg9BA (abort app bot case conseq destroy detach ex fork forkObs frame
  let_ letpair narrow newlock none observe of_eq of_eq_at of_teq op opFresh or release roInv roReg
  slet subEff then_)

end SSA.SC.CEffReg

namespace SSA.SC.CEqLab

export _root_.SSA.Ref.CEqLab9BA (exLab fix fixUnif fixUnifN fixUnifOn fixUnif_pool fixUnique frame
  fst lam left meet narrow of_eq pair refl right slet snd sub symm trans)

end SSA.SC.CEqLab

namespace SSA.SC.CEqReg

export _root_.SSA.Ref.CEqReg9BA (acquire app bot case conseq ctxEq destroy detach ex fork frame
  join left let_ letpair narrow newlock observe of_eq op opFresh or refl release ren right seq seqT
  seqU slet symm trans)

end SSA.SC.CEqReg

namespace SSA.SC.CRefReg

export _root_.SSA.Ref.CRefReg9BA (of_agree of_choice refl)

end SSA.SC.CRefReg

namespace SSA.SC.CValidLabT

export _root_.SSA.Ref.CValidLabT9BA (forget)

end SSA.SC.CValidLabT

namespace SSA.SC.CValidReg

export _root_.SSA.Ref.CValidReg9BA (has out_er retUnit retVar run_triple)

end SSA.SC.CValidReg

namespace SSA.SC.CValidRegT

export _root_.SSA.Ref.CValidRegT9BA (forget not_diverges_cut run_tripleTotal)

end SSA.SC.CValidRegT

namespace SSA.SC.EffAt

export _root_.SSA.Ref.EffAtD16 (bind frame names narrow of_eq of_eq_at roSeg ro_ends then_)

end SSA.SC.EffAt

namespace SSA.SC.EffGens

export _root_.SSA.Ref.EffGens9BA (act mk observe rec std)

end SSA.SC.EffGens

namespace SSA.SC.EffSem

export _root_.SSA.Ref.EffSemD16 (laws mk names rec ro_end std Ψ)

end SSA.SC.EffSem

namespace SSA.SC.EndBisim

export _root_.SSA.EndBisim (comp mono smul symm)

end SSA.SC.EndBisim

namespace SSA.SC.EndMode

export _root_.SSA.EndMode (child main perm perm_inv_perm perm_perm_inv post post_mono post_perm
  post_sub rec stop stop_mono stop_perm stop_sub)

end SSA.SC.EndMode

namespace SSA.SC.EndRel

export _root_.SSA.EndRel (map mono smul symm)

end SSA.SC.EndRel

namespace SSA.SC.EqSem

export _root_.SSA.Ref.EqSemD16 (KeepsEff KeepsEffAt Rel Unif UnifN UnifOn bind bindN dagger forget
  fork frame keepsEff_iff mk ofPool ofSafe ofSafe_unif ofTEq ofTEq_unif pick pool pool_unifN post
  rec refl safe safe' symm trans)

end SSA.SC.EqSem

namespace SSA.SC.EqSem.Sat

export _root_.SSA.Ref.EqSemD16.Sat9BA (mono)

end SSA.SC.EqSem.Sat

namespace SSA.SC.EqSem.Unif

export _root_.SSA.Ref.EqSemD16.Unif (unifN)

end SSA.SC.EqSem.Unif

namespace SSA.SC.EqSem.UnifOn

export _root_.SSA.Ref.EqSemD16.UnifOn (mono)

end SSA.SC.EqSem.UnifOn

namespace SSA.SC.Gives

export _root_.SSA.Gives (anti change mode_unique smul subset)

end SSA.SC.Gives

namespace SSA.SC.NodeRel

export _root_.SSA.NodeRel (map mono smul)

end SSA.SC.NodeRel

namespace SSA.SC.PErases

export _root_.SSA.PErases (addThr detach diverges_left diverges_right done_left done_right dropLock
  dropThr exits_left exits_right fault_left faults_left init joinReady joinReady_left joinable_iff
  left lk mk mode out_eq rec right setLock setTree setTree_left settle settle_thread step_left
  step_right threads tree)

end SSA.SC.PErases

namespace SSA.SC.Pool

export _root_.SSA.Pool (AARel ARRel AcqThen AdvF AdvR AlongRel AtThr BFRel BGe BRel BStep Behind
  Bnd BotCut BsEnv BsThr BudStep BudUp Carries CarriesTh Cfg Chain Comes Cont Corr Covers CutAbove
  CutGE DAMid DARel DBRel DivAt DivF DivG EAct EInv EMove EStep EmpThr Ends Env Exch FFRel FJ FJL
  FJMid FJRel FJThr FSRel Fault Fill Fits FitsAt FrMove FreshRel FutJ GBudUp GInv GMore GStep GThr
  GsThr Head Held HoleTy Img ImgX Infs InlRel IsCut IsThr JFRel JJRel JRel KLe KMap Keeps
  KeepsNames Known LRel Lbl Links LkRel LockE MRel MidL Mix MoreRel Move MvLbl MvOk NDRel NSet
  NoRes NoRight NodeOf OneLd OutLe PRel Pend PoolLe ROut RThr RTree RenRel RsThr Run RunG RunLe
  RunOk RunsFirst SRel SRun SStep SegAt Shown ShowsFinS ShowsInfS ShowsLe ShowsLeS SlMove Slot
  Split Start Step StopOk TAct TRun Take Tbl ThrE ThrL UCore Unret Unst UpTo W3 W3r aa_isim
  absorb_sim acquireN adv_prefix adv_setup adv_sim adv_start advance_fin advance_first advance_inf
  advance_none ahead_isim_detach ahead_isim_join alone_reach_keeps alone_tr_keeps alongRel_start
  ar_isim ar_sreach atThr_congr atThr_smul_iff beside_merge bf_isim bigJoin_join bigJoin_join2
  bigJoin_merge bigJoin_move2 bigJoin_shift bigJoin_shift_iff bigJoin_snd botCut_reach
  botCut_reach_one budUp_sim can_stop can_stopRest carries_out carries_thr carries_tree catch_div
  catch_inf catch_reach cell_of_join covers_seg covers_still cut_reach cut_reach_one da_isim da_mid
  daf_mid destroyN detachK detachN divAt_seg divAt_segSys divAt_still_iff div_beside_iff div_in_seg
  div_resume_iff div_seg div_still_iff empThr_carries end_catch end_rel end_rel_seg ends_still_iff
  estep_still_iff exists_more exits_seg exits_segSys fewer_sim ffK ff_isim ff_split fitsAt_base
  fitsAt_closed fitsAt_one_iff fitsAt_out_iff fitsAt_setThr_tree fitsAt_thr_iff fits_one_iff fjK
  fj_isim fjl_carries_down fjl_carries_up fmap_erase_eq_self fmap_erase_insert
  fmap_erase_insert_comm fmap_erase_insert_self fmap_insert_comm fmap_insert_eq_self
  fmap_insert_erase fmap_single_insert forkN fork_first_switch fork_late fork_past_switch
  fork_then_eq fpK fpR free_of_full fresh_names fresh_sim fs_isim funSupports_rmap
  funSupports_round funSupports_round' funSupports_rounds futJ_of_bot futJ_of_div futJ_of_inf
  futJ_of_reach gate_m gate_marked gate_move_flag gate_of_inv gate_of_ok gate_open gate_sim
  gate_sim_rel gate_step_flag gbudUp_sim gcatch_inf gfewer_sim ghost_smul ghost_supports_iff
  givesPost givesPost_mono gmore_sim gmove_real greserve greserve_move gsys gsys_get_mono
  gsys_inf_bounded gsys_inf_real gsys_move_budget gsys_names_mono gsys_reach_budget guess_agree
  guess_cont_inv guess_map guess_resume halt_div halt_reach halt_sim hdl_none_of_join
  hdl_none_of_sub head_bnd head_botCut head_cont head_cutAbove head_cutGE head_img head_isCut
  img_bot inf_beside_iff inf_in_seg inf_resume_iff inf_seg infs_seg infs_segSys instNominalNSet
  jf_isim jj_isim joinN join_hdl_left join_inter join_runTok_eq join_split_hdl
  keepsNames_of_leftInverse kle_sim leftPost link_inf link_known lk_lead local_first loop_flag
  lrel_eq lrel_inl lrel_noRes_func lrel_noRes_of mainPost map_mul_perm markSys mark_le_gsys
  mem_of_supports_name mem_supp_of_hdl merge_sim merge_sloppy more_names more_sim move_pool
  move_shadow mul_smul_of_fixes_map names_disj names_of_reach names_safe_sub names_step_sub
  names_sub nd_isim newlockN no_cell_of_full no_hdl_of_join no_two_hdl no_two_held not_base_node
  not_base_ret not_infs_still not_isThr_node not_mem_of_join_hdl oneLd_lead one_not_atBot
  one_setThr one_start one_thr_eq only only_mono optTok optTok_none optTok_some out_eq_some
  prel_inl prel_one prel_one_of prod_setThr_tree push push_end push_junction push_links push_start
  reach_beside_iff reach_names reach_of_trunc reach_resume_iff reach_seg reach_still_iff
  reach_trunc real_of_bounded releaseN ren_sim replace_start resume_guess resume_keep resume_merge
  resume_norm rmeas run_mono runs_whole_closed safeD_base_local segMark segSys segSys_le seg_along
  seg_covers seg_divAt seg_exits seg_inf_link seg_infs seg_keeps seg_keeps_marks seg_marks_cases
  seg_tok showsLeS_iff showsLe_iff shows_in_seg shows_of_cut side_adv side_keeps side_setThr
  sim_rel sloppy_move_at_marks sloppy_smul sloppy_supports_iff smul_optTok split_right_node
  split_until sreach_env sreach_of_stuck stSmul start_still step_seg stopN stopOk_empty
  stopOk_stopPost stopPost_smul stopPost_supports sumPost_mono sumPost_subset_univ
  supp_whole_closed supports_iff_supp supports_map_iff supports_node_fun supports_node_step
  supports_pair supports_ret_image supports_tokOne syncPost syncPost_mono sys sys_beside sys_idle
  sys_move_mono sys_resume sys_smul tid tokOne tokOne_val_of_ne tokOne_val_self tr_rel unexchange
  unst_carries w3_keep w3_move w3r_keep w3r_move)

end SSA.SC.Pool

namespace SSA.SC.Pool.AARel

export _root_.SSA.Pool.AARel (done mid rec same start)

end SSA.SC.Pool.AARel

namespace SSA.SC.Pool.ARRel

export _root_.SSA.Pool.ARRel (done mid rec same start)

end SSA.SC.Pool.ARRel

namespace SSA.SC.Pool.AdvF

export _root_.SSA.Pool.AdvF (state)

end SSA.SC.Pool.AdvF

namespace SSA.SC.Pool.AdvR

export _root_.SSA.Pool.AdvR (mk move rec same step)

end SSA.SC.Pool.AdvR

namespace SSA.SC.Pool.AhR

export _root_.SSA.Pool.AhRD16 (fitsAt)

end SSA.SC.Pool.AhR

namespace SSA.SC.Pool.AheadRel

export _root_.SSA.Pool.AheadRelD16 (done mid rec)

end SSA.SC.Pool.AheadRel

namespace SSA.SC.Pool.AtThr

export _root_.SSA.Pool.AtThr (atEnd smul)

end SSA.SC.Pool.AtThr

namespace SSA.SC.Pool.BFRel

export _root_.SSA.Pool.BFRel (done rec run same)

end SSA.SC.Pool.BFRel

namespace SSA.SC.Pool.BGe

export _root_.SSA.Pool.BGe (pred)

end SSA.SC.Pool.BGe

namespace SSA.SC.Pool.BRel

export _root_.SSA.Pool.BRel (of_cont q_eq take)

end SSA.SC.Pool.BRel

namespace SSA.SC.Pool.BStep

export _root_.SSA.Pool.BStep (base base_inv cast fork fresh ids made_subset mem_pool merge node rec
  ret smul stop stopRest supports)

end SSA.SC.Pool.BStep

namespace SSA.SC.Pool.Bdry

export _root_.SSA.Pool.BdryD16 (base brelR eq frelL good goodL ids keptR known knownR memL memR mk
  part «prefix» rec safeL start sub supL supR sup_one sup_state take thr tid transfer)

end SSA.SC.Pool.Bdry

namespace SSA.SC.Pool.Behind

export _root_.SSA.Pool.Behind (act_up eact_down eact_up entry fits_down fits_up of_eq of_fit rec
  running stopped tact)

end SSA.SC.Pool.Behind

namespace SSA.SC.Pool.BsEnv

export _root_.SSA.Pool.BsEnv (env env_move fresh known made rec smul take)

end SSA.SC.Pool.BsEnv

namespace SSA.SC.Pool.BsThr

export _root_.SSA.Pool.BsThr (fresh known made mk rec smul)

end SSA.SC.Pool.BsThr

namespace SSA.SC.Pool.BudStep

export _root_.SSA.Pool.BudStep (congr dec eq_of_not exists_ge free rec unb)

end SSA.SC.Pool.BudStep

namespace SSA.SC.Pool.Carries

export _root_.SSA.Pool.Carries (dropOut dropThr dropTok flip mk putOut rec setThr setTok tbl)

end SSA.SC.Pool.Carries

namespace SSA.SC.Pool.CarriesTh

export _root_.SSA.Pool.CarriesTh (dropThr dropTok mk putOut rec setThr setTok tbl)

end SSA.SC.Pool.CarriesTh

namespace SSA.SC.Pool.Cfg

export _root_.SSA.Pool.Cfg (AtBot AtEnd bigJoin_cont bigJoin_dropTok bigJoin_frame bigJoin_resume
  closed closed_eq_one cont_exists core dom_setThr_tree dropOut dropOut_eq_self dropOut_putOut
  dropOut_putOut_self dropThr dropThr_setThr dropTok dropTok_of_none dropTok_setTok ent_mem_slots
  env_mem_slots env_not_mem_core env_others env_swap env_whole eq_of_hole ext' fill_hole frame_eq
  frame_eq_fork hole hole_dom hole_setThr hole_val ids_setThr ids_subset inl instMulAction instSMul
  lock_mem_slots mem_core_ent mem_core_lock mem_core_out mem_core_thr mem_core_tok mem_slots_smul
  mk none_of_supports one one_dropThr one_setThr out out_mem_slots part part_dropOut part_dropThr
  part_dropTok part_ent_of part_env part_lkDel part_lkIns part_lock_of part_out_of part_putOut
  part_setRest part_setThr part_setThr_tree part_setTok part_smul part_snd_setThr part_thDel
  part_thIns part_thr_of part_tok_none part_tok_of pool pool_smul_node prod_dropThr prod_emp_thr
  prod_iff prod_out_iff prod_smul prod_thr_iff putOut putOut_comm putTok putTok_none putTok_some
  putTok_tok_of_ne putTok_tok_self rec rest rest_mem_slots rest_not_mem_core ret_frame_eq setRest
  setThr setThr_comm setThr_others setThr_putTok_drop setThr_self setThr_setThr setTok slots
  slots_dropOut slots_dropThr slots_dropTok slots_lkDel slots_lkIns slots_putOut slots_setRest
  slots_setThr slots_setThr_tree slots_setTok slots_smul slots_thDel slots_thIns smul_dropOut
  smul_dropThr smul_dropTok smul_mk smul_out smul_pool smul_putOut smul_putTok smul_rest
  smul_setRest smul_setThr smul_setTok smul_toTbl smul_tok smul_tok_val smul_withTbl
  stopPost stopPost_congr
  stopThr supp_rest supp_tokPart supp_tok_val supports_dropOut supports_dropThr supports_dropTok
  supports_iff supports_out supports_prod supports_putOut supports_putTok supports_setRest
  supports_setThr supports_setTok supports_tbl supports_thr supports_tok supports_withTbl take_env
  take_thr thr_mem_slots tok tokPart tokPart_none tokPart_of tok_mem_slots tok_none_of_whole
  tok_whole whole_env withTbl)

end SSA.SC.Pool.Cfg

namespace SSA.SC.Pool.Chain

export _root_.SSA.Pool.Chain (below cons mono rec refl smul trans)

end SSA.SC.Pool.Chain

namespace SSA.SC.Pool.Chain.below

export _root_.SSA.Pool.Chain.below (cons rec refl)

end SSA.SC.Pool.Chain.below

namespace SSA.SC.Pool.Comes

export _root_.SSA.Pool.Comes (of_reach)

end SSA.SC.Pool.Comes

namespace SSA.SC.Pool.Corr

export _root_.SSA.Pool.Corr (addThr detach done_of_out dropLock dropThr fork fresh joinReady leave
  lk lkD lk_free lk_held lk_none main main_not_th mk mono mono3 node of_eq of_pool of_tree out
  out_of_done out_sub pool pool_sub rec ret run setLock setThr stop stopRest sup supports th th_sub
  th_thr thrD tid_inj tree)

end SSA.SC.Pool.Corr

namespace SSA.SC.Pool.Covers

export _root_.SSA.Pool.Covers (rename smul)

end SSA.SC.Pool.Covers

namespace SSA.SC.Pool.DARel

export _root_.SSA.Pool.DARel (done mid rec same start)

end SSA.SC.Pool.DARel

namespace SSA.SC.Pool.DBRel

export _root_.SSA.Pool.DBRel (done mid rec same start)

end SSA.SC.Pool.DBRel

namespace SSA.SC.Pool.DFRel

export _root_.SSA.Pool.DFRelD16 (ahead rec same start)

end SSA.SC.Pool.DFRel

namespace SSA.SC.Pool.DivAt

export _root_.SSA.Pool.DivAt (rename smul)

end SSA.SC.Pool.DivAt

namespace SSA.SC.Pool.DivF

export _root_.SSA.Pool.DivF (div)

end SSA.SC.Pool.DivF

namespace SSA.SC.Pool.DivG

export _root_.SSA.Pool.DivG (of_run of_runs step)

end SSA.SC.Pool.DivG

namespace SSA.SC.Pool.EAct

export _root_.SSA.Pool.EAct (fork fork_fresh frame given_subset gone node rec restrict smul stop
  supports_tbl tact_of_plain thSet)

end SSA.SC.Pool.EAct

namespace SSA.SC.Pool.EMove

export _root_.SSA.Pool.EMove (ahead_down behind_up held mk one_tbl rec smul)

end SSA.SC.Pool.EMove

namespace SSA.SC.Pool.EStep

export _root_.SSA.Pool.EStep (mk rec smul)

end SSA.SC.Pool.EStep

namespace SSA.SC.Pool.Ends

export _root_.SSA.Pool.Ends (rename smul)

end SSA.SC.Pool.Ends

namespace SSA.SC.Pool.Env

export _root_.SSA.Pool.Env (Marks Named Q beside besideMulAction framed framedMulAction gate
  gateMulAction gate_supports ghost ghostAction guess guessMulAction halt haltMulAction idle
  idleMulAction loop loopMulAction mk move part rec resume resumeMulAction seg segAction sloppy
  sloppyMulAction still still_named)

end SSA.SC.Pool.Env

namespace SSA.SC.Pool.Env.Marks

export _root_.SSA.Pool.Env.Marks (mark mk mono move rec smul smul_iff)

end SSA.SC.Pool.Env.Marks

namespace SSA.SC.Pool.Env.Named

export _root_.SSA.Pool.Env.Named (beside framed fresh gate ghost guess halt idle known made mk mono
  move part rec resume seg sloppy supp_part)

end SSA.SC.Pool.Env.Named

namespace SSA.SC.Pool.Env.still

export _root_.SSA.Pool.Env.still (instMulAction)

end SSA.SC.Pool.Env.still

namespace SSA.SC.Pool.Equiv

export _root_.SSA.Pool.EquivRev (bind_left dagger frame mono of_agreeNom out_closed replace unif)

end SSA.SC.Pool.Equiv

namespace SSA.SC.Pool.EquivS

export _root_.SSA.Pool.EquivSRev (acquire_acquire acquire_release commute_ro detach_fork
  detach_past discard_ro duplicate_ro forget fork_first fork_fork fork_join fork_past join_join
  newlock_destroy of_cut replace symm trans)

end SSA.SC.Pool.EquivS

namespace SSA.SC.Pool.Exch

export _root_.SSA.Pool.Exch (fitsAt inv merge_right mono out_eq pool_dom rec same side smul
  split_right supports swap tok_eq transfer)

end SSA.SC.Pool.Exch

namespace SSA.SC.Pool.FFRel

export _root_.SSA.Pool.FFRel (done mid rec same start)

end SSA.SC.Pool.FFRel

namespace SSA.SC.Pool.FJ

export _root_.SSA.Pool.FJ (dropOut dropThr dropTok mem_pool mk na no_a no_out no_tok
  of_setThr_right_a of_setThr_right_t out putOut rec rest setRest setThr setThr_left setThr_right
  setThr_right_t setTok tbl th_a thr tok tok_a withTbl_down withTbl_up)

end SSA.SC.Pool.FJ

namespace SSA.SC.Pool.FJMid

export _root_.SSA.Pool.FJMid (finish start step_body step_child stop_join_eq)

end SSA.SC.Pool.FJMid

namespace SSA.SC.Pool.FJRel

export _root_.SSA.Pool.FJRel (ahead mid rec same start)

end SSA.SC.Pool.FJRel

namespace SSA.SC.Pool.FJThr

export _root_.SSA.Pool.FJThr (bot_down eq fits_down fits_stopped fits_up fj fork_swap hd merged
  mid_ret mk move_down move_up ne no_hdl no_hdl_s not_detach not_join ofL rec split start start2
  step_body step_child step_down_all step_down_body step_other_down step_other_up step_par_down
  step_par_up step_up_all stopThr_ahead thr_a thr_s thr_t toL trun_down trun_par_down trun_par_up
  trun_up unst)

end SSA.SC.Pool.FJThr

namespace SSA.SC.Pool.FRel

export _root_.SSA.Pool.FRelRev (end_inv hybrid ids q_eq setPool)

end SSA.SC.Pool.FRel

namespace SSA.SC.Pool.FSRel

export _root_.SSA.Pool.FSRel (done rec run same stopped)

end SSA.SC.Pool.FSRel

namespace SSA.SC.Pool.Fault

export _root_.SSA.Pool.Fault (acquire base destroy detach fork join newlock rec release stop)

end SSA.SC.Pool.Fault

namespace SSA.SC.Pool.Fill

export _root_.SSA.Pool.Fill (Supports)

end SSA.SC.Pool.Fill

namespace SSA.SC.Pool.Fill.CtxEq

export _root_.SSA.Pool.Fill.CtxEqRev (ctxLe)

end SSA.SC.Pool.Fill.CtxEq

namespace SSA.SC.Pool.Fits

export _root_.SSA.Pool.Fits (smul)

end SSA.SC.Pool.Fits

namespace SSA.SC.Pool.FitsAt

export _root_.SSA.Pool.FitsAt (acquire agree detach fill fork good hole hole_frame join join_env
  join_of_out join_of_thr keeps mk one_part_eq out prod rec smul supp_env thr_join unfork unframe
  unique whole_eq)

end SSA.SC.Pool.FitsAt

namespace SSA.SC.Pool.ForkSt

export _root_.SSA.Pool.ForkStRev (mk rec)

end SSA.SC.Pool.ForkSt

namespace SSA.SC.Pool.FrMove

export _root_.SSA.Pool.FrMove (free give keep rec)

end SSA.SC.Pool.FrMove

namespace SSA.SC.Pool.FrRel

export _root_.SSA.Pool.FrRelRev (atBot_iff done one out rec thr)

end SSA.SC.Pool.FrRel

namespace SSA.SC.Pool.FreshRel

export _root_.SSA.Pool.FreshRel (known)

end SSA.SC.Pool.FreshRel

namespace SSA.SC.Pool.FutJ

export _root_.SSA.Pool.FutJ (divF)

end SSA.SC.Pool.FutJ

namespace SSA.SC.Pool.GInv

export _root_.SSA.Pool.GInv (env good known mk more move rec setThr)

end SSA.SC.Pool.GInv

namespace SSA.SC.Pool.GStep

export _root_.SSA.Pool.GStep (mk rec)

end SSA.SC.Pool.GStep

namespace SSA.SC.Pool.GThr

export _root_.SSA.Pool.GThr (bot mk rec)

end SSA.SC.Pool.GThr

namespace SSA.SC.Pool.Good

export _root_.SSA.Pool.GoodRev (left mono move reach run run_not_fault setThr step)

end SSA.SC.Pool.Good

namespace SSA.SC.Pool.GoodQ

export _root_.SSA.Pool.GoodQRev (fits good mk mono move not_fault of_dropThr of_setThr only_setThr
  rec run safe safe_other step)

end SSA.SC.Pool.GoodQ

namespace SSA.SC.Pool.GsThr

export _root_.SSA.Pool.GsThr (rec resume thr)

end SSA.SC.Pool.GsThr

namespace SSA.SC.Pool.Head

export _root_.SSA.Pool.Head (flip node node_inv rec ret ret_inv)

end SSA.SC.Pool.Head

namespace SSA.SC.Pool.Held

export _root_.SSA.Pool.Held (fitsAt of_acquire release sub)

end SSA.SC.Pool.Held

namespace SSA.SC.Pool.HoleTy

export _root_.SSA.Pool.HoleTy (mk post pre rec)

end SSA.SC.Pool.HoleTy

namespace SSA.SC.Pool.Holed

export _root_.SSA.Pool.HoledRev (below bind conseq equiv fork hole le loop node rec safe tree)

end SSA.SC.Pool.Holed

namespace SSA.SC.Pool.Holed.below

export _root_.SSA.Pool.HoledRev.below (bind conseq fork hole loop rec tree)

end SSA.SC.Pool.Holed.below

namespace SSA.SC.Pool.Infs

export _root_.SSA.Pool.Infs (smul)

end SSA.SC.Pool.Infs

namespace SSA.SC.Pool.IsThr

export _root_.SSA.Pool.IsThr (smul)

end SSA.SC.Pool.IsThr

namespace SSA.SC.Pool.JFRel

export _root_.SSA.Pool.JFRel (done mid rec same)

end SSA.SC.Pool.JFRel

namespace SSA.SC.Pool.JJRel

export _root_.SSA.Pool.JJRel (done mid rec same start)

end SSA.SC.Pool.JJRel

namespace SSA.SC.Pool.JRel

export _root_.SSA.Pool.JRel (mk mono rec shift split)

end SSA.SC.Pool.JRel

namespace SSA.SC.Pool.KMap

export _root_.SSA.Pool.KMap (add add_mono get get_add_of_ne get_add_self get_eq_empty get_subset
  get_subset_add smul_add smul_get supports_add)

end SSA.SC.Pool.KMap

namespace SSA.SC.Pool.Keeps

export _root_.SSA.Pool.Keeps (join)

end SSA.SC.Pool.Keeps

namespace SSA.SC.Pool.Kept

export _root_.SSA.Pool.KeptRev (gone good mk mono move out reach rec step sys_move sys_step unret)

end SSA.SC.Pool.Kept

namespace SSA.SC.Pool.Known

export _root_.SSA.Pool.Known (env made mk mono move one_tree pool reach rec seg seg_state setThr
  start state step supp_whole supports_whole whole_sub)

end SSA.SC.Pool.Known

namespace SSA.SC.Pool.LCell

export _root_.SSA.Pool.LCell (setHeld_setHeld_of)

end SSA.SC.Pool.LCell

namespace SSA.SC.Pool.LRel

export _root_.SSA.Pool.LRel (cont eq flip made_noRes names_noRes node not_cont quiet rec
  smul_noRes)

end SSA.SC.Pool.LRel

namespace SSA.SC.Pool.Lbl

export _root_.SSA.Pool.Lbl (IsLk acquire adj adj_plain destroy detach fork given head instMulAction
  instSMul join learnt lockOf made made_smul names new new_smul newlock plain plain_smul rec
  release smul_acquire smul_destroy smul_detach smul_fork smul_join smul_newlock smul_release
  smul_stop stop supports_iff thrOf)

end SSA.SC.Pool.Lbl

namespace SSA.SC.Pool.Le

export _root_.SSA.Pool.LeRev (bind_left bind_left_of_safeD dagger dagger_cutOff dagger_rounds frame
  mono out_closed poolLe replace rounds rounds_unif rounds_unif' unif unif' unif_cutBot
  unif_cutOff)

end SSA.SC.Pool.Le

namespace SSA.SC.Pool.LeS

export _root_.SSA.Pool.LeSRev (acquire_acquire acquire_release bind_elim bind_right detach_fork
  detach_past diverges_closed exitsTo_closed first_fork forget fork fork_detach fork_first
  fork_fork fork_join fork_past join_fork join_join mk mono node of_cut past_detach past_fork
  poolLe poolLe₂ rec refl replace safe safe' shows stop_mono thr trans)

end SSA.SC.Pool.LeS

namespace SSA.SC.Pool.Links

export _root_.SSA.Pool.Links (below cons rec refl)

end SSA.SC.Pool.Links

namespace SSA.SC.Pool.Links.below

export _root_.SSA.Pool.Links.below (cons rec refl)

end SSA.SC.Pool.Links.below

namespace SSA.SC.Pool.LkRel

export _root_.SSA.Pool.LkRel (mk rec same)

end SSA.SC.Pool.LkRel

namespace SSA.SC.Pool.LockE

export _root_.SSA.Pool.LockE (free held instMulAction instSMul isHeld part rec smul_free smul_held
  smul_isHeld st supp_of_free supports_free)

end SSA.SC.Pool.LockE

namespace SSA.SC.Pool.LoopHyp

export _root_.SSA.Pool.LoopHypD16 (goes_smul goes_supports hE hI hJ hJ' hJK hK hKJ hM hN hW hc hc'
  hcs hcs' hlam hle hrho hsem mk mono rec same)

end SSA.SC.Pool.LoopHyp

namespace SSA.SC.Pool.MRel

export _root_.SSA.Pool.MRel (dom_eq empty erase flip insert left mapVal_left mono none_left
  none_right refl right single)

end SSA.SC.Pool.MRel

namespace SSA.SC.Pool.Mix

export _root_.SSA.Pool.Mix (cases disjoint dom_left dom_right empty_right erase_left erase_right
  func insert_left insert_right left left_none mem_dom none_iff right right_none single_erase smul
  symm)

end SSA.SC.Pool.Mix

namespace SSA.SC.Pool.Move

export _root_.SSA.Pool.Move (carry cont cont_inv cont_out frame given_subset ids merge_env no_run
  node node_inv ok one out_disj out_down out_eq out_sub out_up pool_eq quiet quiet_inv rec rel
  restrict setThr smul split_env supports thr_down thr_up tok_of unret unstop whole_runs)

end SSA.SC.Pool.Move

namespace SSA.SC.Pool.MvLbl

export _root_.SSA.Pool.MvLbl (cont given given_subset_names instMulAction instSMul made made_smul
  names node quiet rec smul_cont smul_node smul_quiet supports_iff)

end SSA.SC.Pool.MvLbl

namespace SSA.SC.Pool.MvOk

export _root_.SSA.Pool.MvOk (smul)

end SSA.SC.Pool.MvOk

namespace SSA.SC.Pool.NDRel

export _root_.SSA.Pool.NDRel (done mid rec same start)

end SSA.SC.Pool.NDRel

namespace SSA.SC.Pool.NSet

export _root_.SSA.Pool.NSet (mk rec smul_val subset_of_supports val)

end SSA.SC.Pool.NSet

namespace SSA.SC.Pool.NoRight

export _root_.SSA.Pool.NoRight (emove estep)

end SSA.SC.Pool.NoRight

namespace SSA.SC.Pool.NodeOf

export _root_.SSA.Pool.NodeOf (acquire cast destroy detach join made made_subset new_eq newlock
  plain rec release smul)

end SSA.SC.Pool.NodeOf

namespace SSA.SC.Pool.OneLd

export _root_.SSA.Pool.OneLd (mk rec same)

end SSA.SC.Pool.OneLd

namespace SSA.SC.Pool.PRel

export _root_.SSA.Pool.PRel (cont_func cont_of_shadow cont_setThr dropOut dropThr dropTok
  eq_of_dom_empty eq_of_empty eq_of_empty_eq fitsAt fitsAt_iff fits_iff flip mk mono out out_empty
  part_eq pool putOut rec rest setRest setThr setTok slots_eq tbl thr thr' tok tokPart_eq withTbl)

end SSA.SC.Pool.PRel

namespace SSA.SC.Pool.Part

export _root_.SSA.Pool.Part (none_of_supports)

end SSA.SC.Pool.Part

namespace SSA.SC.Pool.Pend

export _root_.SSA.Pool.Pend (back front mk rec)

end SSA.SC.Pool.Pend

namespace SSA.SC.Pool.PoolLe

export _root_.SSA.Pool.PoolLe (covers divAt ends infs mk of_isim of_isim_ren of_sreach of_sreach_le
  of_until rec refl runLe trans)

end SSA.SC.Pool.PoolLe

namespace SSA.SC.Pool.Rel

export _root_.SSA.Pool.RelRev (backward backward_step corr divG flush forward good gstep gstep'
  init leave mk of_step poolDiverges rec run_back runs safe whole whole_eq)

end SSA.SC.Pool.Rel

namespace SSA.SC.Pool.RenRel

export _root_.SSA.Pool.RenRel (more of_more)

end SSA.SC.Pool.RenRel

namespace SSA.SC.Pool.RsThr

export _root_.SSA.Pool.RsThr (rec resume thr)

end SSA.SC.Pool.RsThr

namespace SSA.SC.Pool.Run

export _root_.SSA.Pool.Run (below move nil rec step)

end SSA.SC.Pool.Run

namespace SSA.SC.Pool.Run.below

export _root_.SSA.Pool.Run.below (move nil rec step)

end SSA.SC.Pool.Run.below

namespace SSA.SC.Pool.RunG

export _root_.SSA.Pool.RunG (below disjoint of_chain rec refl single snoc step subset trans)

end SSA.SC.Pool.RunG

namespace SSA.SC.Pool.RunG.below

export _root_.SSA.Pool.RunG.below (rec refl step)

end SSA.SC.Pool.RunG.below

namespace SSA.SC.Pool.RunLe

export _root_.SSA.Pool.RunLe («catch» covers div divAt ends inf mk of_reach reach rec trans)

end SSA.SC.Pool.RunLe

namespace SSA.SC.Pool.RunOk

export _root_.SSA.Pool.RunOk (of_eq)

end SSA.SC.Pool.RunOk

namespace SSA.SC.Pool.SRel

export _root_.SSA.Pool.SRel (back env front inv mk mono rec split)

end SSA.SC.Pool.SRel

namespace SSA.SC.Pool.SRun

export _root_.SSA.Pool.SRun (reach)

end SSA.SC.Pool.SRun

namespace SSA.SC.Pool.SStep

export _root_.SSA.Pool.SStep (front inv mk rec step)

end SSA.SC.Pool.SStep

namespace SSA.SC.Pool.SafeRet

export _root_.SSA.Pool.SafeRetRev (frame good_one mono)

end SSA.SC.Pool.SafeRet

namespace SSA.SC.Pool.ShLe

export _root_.SSA.Pool.ShLeB387 (fewer fin inf mk mono more of_lead of_poolLe of_reach of_runsFirst
  poolLe rec refl rename trans)

end SSA.SC.Pool.ShLe

namespace SSA.SC.Pool.Shown

export _root_.SSA.Pool.Shown (upTo)

end SSA.SC.Pool.Shown

namespace SSA.SC.Pool.ShowsFinS

export _root_.SSA.Pool.ShowsFinS (covers ends mk rec shows)

end SSA.SC.Pool.ShowsFinS

namespace SSA.SC.Pool.ShowsInfS

export _root_.SSA.Pool.ShowsInfS (divAt infs mk rec)

end SSA.SC.Pool.ShowsInfS

namespace SSA.SC.Pool.ShowsLeS

export _root_.SSA.Pool.ShowsLeS (covers divAt ends forget inf infs mk mono of_cut rec refl
  stop_mono trans)

end SSA.SC.Pool.ShowsLeS

namespace SSA.SC.Pool.SlMove

export _root_.SSA.Pool.SlMove (at_marks bot env keeps rec thr)

end SSA.SC.Pool.SlMove

namespace SSA.SC.Pool.Slot

export _root_.SSA.Pool.Slot (ent env instMulAction instSMul lock out rec rest smul_ent smul_env
  smul_lock smul_out smul_rest smul_thr smul_tok thr tok)

end SSA.SC.Pool.Slot

namespace SSA.SC.Pool.Split

export _root_.SSA.Pool.Split (atBot_iff carries core_disj core_eq core_iff dropOut_left
  dropOut_right dropThr_left dropThr_right dropTok_left dropTok_right fitsAt_left fitsAt_of_left
  func lk_left lk_right mk nil out out_sub_left out_sub_right part_left part_right pool
  pool_sub_left pool_sub_right prod_iff putOut_left putOut_right putTok_right rec rest setRest_left
  setRest_right setThr_left setThr_right setTok_left setTok_right shift side_exists smul start
  start_right tbl th_left th_right tok tokL tokPart_left_out tokPart_right tokPart_right_out tokR
  tok_left tok_left' tok_left_none tok_left_out tok_right tok_right' tok_right_none tok_right_out
  withTbl)

end SSA.SC.Pool.Split

namespace SSA.SC.Pool.Start

export _root_.SSA.Pool.Start (env id known mk mono part rec state tbl tok)

end SSA.SC.Pool.Start

namespace SSA.SC.Pool.Step

export _root_.SSA.Pool.Step (acquire acquire_inv base base_inv carry carry_ren carry_th carry_th_of
  cast cont destroy destroy_inv detach detachN_eq detach_inv emp_thr fits fitsAt fitsAt_fst fork
  fork_inv frame frame_of_fits grow_or_gone ids join joinN_eq join_inv keeps made_subset mem_pool
  merge_left ne_bot newlock newlock_inv node_inv node_link not_bot of_nodeOf out_down out_eq out_up
  pool_dom pool_val_other rec rel release release_inv ret ret_inv runs_sub setTree smul split_left
  stop stopRest stop_inv supports thr_down thr_up tok_of unemp_thr unret unstop whole)

end SSA.SC.Pool.Step

namespace SSA.SC.Pool.StopOk

export _root_.SSA.Pool.StopOk (mono stopPost)

end SSA.SC.Pool.StopOk

namespace SSA.SC.Pool.Sync

export _root_.SSA.Pool.SyncRev (atBot eq_of_empty good left mk mono move ne_inr no_inr one poolLe
  poolLe_none rec right shadow step switch)

end SSA.SC.Pool.Sync

namespace SSA.SC.Pool.SyncSt

export _root_.SSA.Pool.SyncStRev (mk rec)

end SSA.SC.Pool.SyncSt

namespace SSA.SC.Pool.Sys

export _root_.SSA.Pool.Sys (ext')

end SSA.SC.Pool.Sys

namespace SSA.SC.Pool.TAct

export _root_.SSA.Pool.TAct (acquire acquire_inv destroy destroy_inv detach detach_inv fitsAt
  fitsAt_env fitsAt_thr fitsAt_thr_fst fitsAt_thr_lk fork fork_inv frame given_subset good join
  join_inv lkSet lockOf_ne_of_full lockOf_ne_of_held names_subset newlock newlock_inv rec release
  release_inv restrict smul stop stop_inv supp_part supports_tbl thDel_down thSet)

end SSA.SC.Pool.TAct

namespace SSA.SC.Pool.TRun

export _root_.SSA.Pool.TRun (below names rec ret srun step)

end SSA.SC.Pool.TRun

namespace SSA.SC.Pool.TRun.below

export _root_.SSA.Pool.TRun.below (rec ret step)

end SSA.SC.Pool.TRun.below

namespace SSA.SC.Pool.Tbl

export _root_.SSA.Pool.Tbl (Agree Good instMulAction instSMul lk lkDel lkDel_lkIns lkIns lkIns_comm
  lkIns_lkIns lkIns_self lkSet lkSet_lkDel lkSet_lkIns lkSet_val_of_ne mk nil rec smul_lk
  smul_lkDel smul_lkIns smul_nil smul_th smul_thDel smul_thIns supports_iff supports_lk
  supports_lkDel supports_lkIns supports_nil supports_th supports_thDel supports_thIns th thDel
  thDel_comm thDel_of_none thDel_thIns_comm thDel_thIns_self thIns thIns_comm thIns_self
  thIns_thDel thIns_thIns thSet thSet_lk thSet_lkDel thSet_lkIns thSet_thDel thSet_thIns
  thSet_val_of_ne thSet_val_self)

end SSA.SC.Pool.Tbl

namespace SSA.SC.Pool.Tbl.Agree

export _root_.SSA.Pool.Tbl.Agree (cells hdls lkDel lkIns mk rec runDel runIns runs smul stopped
  thDel thIns thStop)

end SSA.SC.Pool.Tbl.Agree

namespace SSA.SC.Pool.Tbl.Good

export _root_.SSA.Pool.Tbl.Good (free lkDel lkIns mk precise rec smul stopped thDel thIns)

end SSA.SC.Pool.Tbl.Good

namespace SSA.SC.Pool.ThrE

export _root_.SSA.Pool.ThrE (instMulAction instSMul part rec running smul_running smul_stopped
  stopped supp_of_stopped supports_stopped)

end SSA.SC.Pool.ThrE

namespace SSA.SC.Pool.UCore

export _root_.SSA.Pool.UCore (back env front mk rec spin)

end SSA.SC.Pool.UCore

namespace SSA.SC.Pool.UnifHyp

export _root_.SSA.Pool.UnifHypRev (hE hI hJ hJ' hM hW hc hc' hcs hcs' hsem hτJ hτs loopHyp loopHyp'
  mk mono rec safe_rmap safe_rounds' safe_rounds_rmap)

end SSA.SC.Pool.UnifHyp

namespace SSA.SC.Pool.Unret

export _root_.SSA.Pool.Unret (atBot carries eq_of_empty fitsAt func ids mk out_dom pend pool_dom
  prod rec refl rest resume ret same single slot sub_out tbl tok)

end SSA.SC.Pool.Unret

namespace SSA.SC.Pool.Unst

export _root_.SSA.Pool.Unst (dropOut dropThr dropTok mem_pool no_thr out putOut setRest setThr
  setTok tbl th thr tok withTbl)

end SSA.SC.Pool.Unst

namespace SSA.SC.Pool.UpTo

export _root_.SSA.Pool.UpTo (comp mono)

end SSA.SC.Pool.UpTo

namespace SSA.SC.PoolEqAt

export _root_.SSA.Ref.PoolEqAt9BA (commuteRo ctxEq discard duplicate equiv out_eq)

end SSA.SC.PoolEqAt

namespace SSA.SC.PoolRel

export _root_.SSA.Ref.PoolRelD16 (bind dagger forget fork frame refl safe symm trans)

end SSA.SC.PoolRel

namespace SSA.SC.RelAt

export _root_.SSA.Ref.RelAtD16 (bind forget frame narrow post refl safeAt symm trans)

end SSA.SC.RelAt

namespace SSA.SC.SafeAt

export _root_.SSA.Ref.SafeAtD16 (bind frame names narrow)

end SSA.SC.SafeAt

namespace SSA.SC.SafeP

export _root_.SSA.Ref.SafeP (frame names)

end SSA.SC.SafeP

namespace SSA.SC.SafePT

export _root_.SSA.Ref.SafePT (frame names safeP)

end SSA.SC.SafePT

namespace SSA.SC.Std

export _root_.SSA.Std (Body Fml SBase SPOp alloc_outcome_eq base erase_set_eq erase_single flipSpec
  flipSpec_valid flip_nonempty join_erase_single lockCell mem_dom_right mem_dom_single noHeld
  noHeld_statePart not_deterministic_flip not_mem_dom_left not_mem_dom_right numT_ren
  of_join_single precise room_of_dom_subset set_eq_self set_erase set_set set_single single_inj
  single_val_self smul_statePart statePart step_flip supp_choice supp_punit w2)

end SSA.SC.Std

namespace SSA.SC.Std.Body

export _root_.SSA.Std.Body (emp hdl instNominal instSMulFinPerm lock mem_sem_emp mem_sem_hdl
  mem_sem_lock mem_sem_pt mem_sem_ptAny mem_sem_star mul_smul' names noHeld one_smul' precise pt
  ptAny rec sem sem_smul smul smul_emp smul_eq_self smul_hdl smul_lock smul_pt smul_ptAny smul_star
  star)

end SSA.SC.Std.Body

namespace SSA.SC.Std.BodyIn

export _root_.SSA.Std.BodyInD16 («at» at_smul emp fml fml_lv fml_wk hdl lock mk pt ptAny rec star
  wk)

end SSA.SC.Std.BodyIn

namespace SSA.SC.Std.CEq

export _root_.SSA.Std.CEq9BA (cong_std ctxEq_std ctxEq_std_inner ctxEq_std_of_thr
  exits_closed_ctx_std_inner exits_ctx_std_inner out_closed_ctx_std_inner out_ctx_std
  out_ctx_std_inner out_ctx_std_of_thr poolEqAt_std poolEqAt_std_inner poolEqAt_std_of_thr
  sound_std sound_std_inner sound_std_of_thr sound_std_teq teqAt_ctx_std_inner teqAt_std_inner)

end SSA.SC.Std.CEq

namespace SSA.SC.Std.Fml

export _root_.SSA.Std.Fml (body instNominalOfDecidableEq instNonempty instSMulFinPerm lv mk rec sem
  smul_body smul_lv smul_mk)

end SSA.SC.Std.Fml

namespace SSA.SC.Std.SBase

export _root_.SSA.Std.SBase (lck loc rec tid val)

end SSA.SC.Std.SBase

namespace SSA.SC.Std.SEOp

export _root_.SSA.Std.SEOpD16 (alloc flip free read rec write)

end SSA.SC.Std.SEOp

namespace SSA.SC.Std.SPOp

export _root_.SSA.Std.SPOp (num ptr rec)

end SSA.SC.Std.SPOp

namespace SSA.SC.Std.ax

export _root_.SSA.Std.ax9BA (allocFree allocWrite commute flipAssoc flipCommute flipDiscard
  flipSwap read rec writeFree writeSame writeWrite)

end SSA.SC.Std.ax

namespace SSA.SC.Std.base

export _root_.SSA.Std.base (nominal)

end SSA.SC.Std.base

namespace SSA.SC.TEqAt

export _root_.SSA.Ref.TEqAt9BA (exits_eq out_eq poolEqAt showsFin symm teq_univ valid_left
  valid_right)

end SSA.SC.TEqAt

namespace SSA.SC.TEqMono

export _root_.SSA.Ref.TEqMonoD16 (bind dagger forget fork frame poolRel refl safe symm trans)

end SSA.SC.TEqMono

namespace SSA.SC.Three

export _root_.SSA.Ref.Three (one pick rec three two)

end SSA.SC.Three

namespace SSA.SC.regHoles

export _root_.SSA.Ref.regHolesD16 (instArg instRet)

end SSA.SC.regHoles

-- The versions of these declarations have different final name components.
-- Register each alias explicitly, rejecting conflicts before extending the environment.
open Lean in
run_cmd do
  let names : Array (Name × Name) := #[
    (`SSA.SC.AgreeAt, ``SSA.Ref.AgreeAt9BA),
    (`SSA.SC.CEffLab, ``SSA.Ref.CEffLab9BA),
    (`SSA.SC.CEffReg, ``SSA.Ref.CEffReg9BA),
    (`SSA.SC.CEqLab, ``SSA.Ref.CEqLab9BA),
    (`SSA.SC.CEqReg, ``SSA.Ref.CEqReg9BA),
    (`SSA.SC.CRefReg, ``SSA.Ref.CRefReg9BA),
    (`SSA.SC.CValidLabT, ``SSA.Ref.CValidLabT9BA),
    (`SSA.SC.CValidReg, ``SSA.Ref.CValidReg9BA),
    (`SSA.SC.CValidRegT, ``SSA.Ref.CValidRegT9BA),
    (`SSA.SC.EffAt, ``SSA.Ref.EffAtD16),
    (`SSA.SC.EffGens, ``SSA.Ref.EffGens9BA),
    (`SSA.SC.EffSem, ``SSA.Ref.EffSemD16),
    (`SSA.SC.EqSem, ``SSA.Ref.EqSemD16),
    (`SSA.SC.EqSem.DetSound, ``SSA.Ref.EqSemD16.DetSound9BA),
    (`SSA.SC.EqSem.Sat, ``SSA.Ref.EqSemD16.Sat9BA),
    (`SSA.SC.EqSem.ofSafe_detSound, ``SSA.Ref.EqSemD16.ofSafe_detSound9BA),
    (`SSA.SC.EqSem.ofSafe_sat, ``SSA.Ref.EqSemD16.ofSafe_sat9BA),
    (`SSA.SC.EqSem.ofTEq_detSound, ``SSA.Ref.EqSemD16.ofTEq_detSound9BA),
    (`SSA.SC.Pool.AcqThen.of_safeD, ``SSA.Pool.AcqThen.of_safeDRev),
    (`SSA.SC.Pool.AhR, ``SSA.Pool.AhRD16),
    (`SSA.SC.Pool.AheadRel, ``SSA.Pool.AheadRelD16),
    (`SSA.SC.Pool.BRel.sub, ``SSA.Pool.BRel.subD16),
    (`SSA.SC.Pool.Bdry, ``SSA.Pool.BdryD16),
    (`SSA.SC.Pool.Cfg.ids_of_supports, ``SSA.Pool.Cfg.ids_of_supportsD16),
    (`SSA.SC.Pool.Cfg.one_ids, ``SSA.Pool.Cfg.one_idsD16),
    (`SSA.SC.Pool.Cfg.one_out, ``SSA.Pool.Cfg.one_outD16),
    (`SSA.SC.Pool.Cfg.sans, ``SSA.Pool.Cfg.sansD16),
    (`SSA.SC.Pool.Cfg.sans_ids, ``SSA.Pool.Cfg.sans_idsD16),
    (`SSA.SC.Pool.Cfg.setThr_one, ``SSA.Pool.Cfg.setThr_oneD16),
    (`SSA.SC.Pool.DFRel, ``SSA.Pool.DFRelD16),
    (`SSA.SC.Pool.EMove.good, ``SSA.Pool.EMove.goodRev),
    (`SSA.SC.Pool.EStep.good, ``SSA.Pool.EStep.goodRev),
    (`SSA.SC.Pool.Env.loopC, ``SSA.Pool.Env.loopCD16),
    (`SSA.SC.Pool.Env.loopCMulAction, ``SSA.Pool.Env.loopCMulActionD16),
    (`SSA.SC.Pool.Env.loopR, ``SSA.Pool.Env.loopRD16),
    (`SSA.SC.Pool.Equiv, ``SSA.Pool.EquivRev),
    (`SSA.SC.Pool.EquivS, ``SSA.Pool.EquivSRev),
    (`SSA.SC.Pool.FRel, ``SSA.Pool.FRelRev),
    (`SSA.SC.Pool.Fill.CtxEq, ``SSA.Pool.Fill.CtxEqRev),
    (`SSA.SC.Pool.Fill.CtxLe, ``SSA.Pool.Fill.CtxLeRev),
    (`SSA.SC.Pool.Fill.Equiv, ``SSA.Pool.Fill.EquivRev),
    (`SSA.SC.Pool.Fill.Has, ``SSA.Pool.Fill.HasRev),
    (`SSA.SC.Pool.Fill.Le, ``SSA.Pool.Fill.LeRev),
    (`SSA.SC.Pool.Fill.ctxEq, ``SSA.Pool.Fill.ctxEqRev),
    (`SSA.SC.Pool.Fill.ctxLe, ``SSA.Pool.Fill.ctxLeRev),
    (`SSA.SC.Pool.ForkSt, ``SSA.Pool.ForkStRev),
    (`SSA.SC.Pool.FrRel, ``SSA.Pool.FrRelRev),
    (`SSA.SC.Pool.Goes, ``SSA.Pool.GoesD16),
    (`SSA.SC.Pool.Good, ``SSA.Pool.GoodRev),
    (`SSA.SC.Pool.GoodQ, ``SSA.Pool.GoodQRev),
    (`SSA.SC.Pool.Holed, ``SSA.Pool.HoledRev),
    (`SSA.SC.Pool.Kept, ``SSA.Pool.KeptRev),
    (`SSA.SC.Pool.Le, ``SSA.Pool.LeRev),
    (`SSA.SC.Pool.LeS, ``SSA.Pool.LeSRev),
    (`SSA.SC.Pool.LoopHyp, ``SSA.Pool.LoopHypD16),
    (`SSA.SC.Pool.PoolLe.xle, ``SSA.Pool.PoolLe.xleD16),
    (`SSA.SC.Pool.Rel, ``SSA.Pool.RelRev),
    (`SSA.SC.Pool.RunG.res_eq, ``SSA.Pool.RunG.res_eqRev),
    (`SSA.SC.Pool.SafeRet, ``SSA.Pool.SafeRetRev),
    (`SSA.SC.Pool.ShLe, ``SSA.Pool.ShLeB387),
    (`SSA.SC.Pool.ShowsFinS.exitsTo_closed, ``SSA.Pool.ShowsFinS.exitsTo_closedRev),
    (`SSA.SC.Pool.ShowsLeS.fin, ``SSA.Pool.ShowsLeS.finRev),
    (`SSA.SC.Pool.Step.safe_self, ``SSA.Pool.Step.safe_selfRev),
    (`SSA.SC.Pool.Step.split_right, ``SSA.Pool.Step.split_rightRev),
    (`SSA.SC.Pool.Step.unframe, ``SSA.Pool.Step.unframeRev),
    (`SSA.SC.Pool.Sync, ``SSA.Pool.SyncRev),
    (`SSA.SC.Pool.SyncSt, ``SSA.Pool.SyncStRev),
    (`SSA.SC.Pool.TAct.unframe_hdl, ``SSA.Pool.TAct.unframe_hdlRev),
    (`SSA.SC.Pool.UnifHyp, ``SSA.Pool.UnifHypRev),
    (`SSA.SC.Pool.ahR_carries, ``SSA.Pool.ahR_carriesD16),
    (`SSA.SC.Pool.ahead_isim, ``SSA.Pool.ahead_isimD16),
    (`SSA.SC.Pool.along_seg, ``SSA.Pool.along_segD16),
    (`SSA.SC.Pool.bdry_div_stage, ``SSA.Pool.bdry_div_stageD16),
    (`SSA.SC.Pool.bdry_inf_stage, ``SSA.Pool.bdry_inf_stageD16),
    (`SSA.SC.Pool.beside_split, ``SSA.Pool.beside_splitRev),
    (`SSA.SC.Pool.can_acquire, ``SSA.Pool.can_acquireRev),
    (`SSA.SC.Pool.can_base, ``SSA.Pool.can_baseRev),
    (`SSA.SC.Pool.can_destroy, ``SSA.Pool.can_destroyRev),
    (`SSA.SC.Pool.can_detach, ``SSA.Pool.can_detachRev),
    (`SSA.SC.Pool.can_fork, ``SSA.Pool.can_forkRev),
    (`SSA.SC.Pool.can_join, ``SSA.Pool.can_joinRev),
    (`SSA.SC.Pool.can_newlock, ``SSA.Pool.can_newlockRev),
    (`SSA.SC.Pool.can_release, ``SSA.Pool.can_releaseRev),
    (`SSA.SC.Pool.db_isim, ``SSA.Pool.db_isimRev),
    (`SSA.SC.Pool.dfb_isim, ``SSA.Pool.dfb_isimD16),
    (`SSA.SC.Pool.divAt_loop, ``SSA.Pool.divAt_loopD16),
    (`SSA.SC.Pool.divF_loop, ``SSA.Pool.divF_loopD16),
    (`SSA.SC.Pool.diverges_closed_iff, ``SSA.Pool.diverges_closed_iffRev),
    (`SSA.SC.Pool.diverges_closed_iff_divAt, ``SSA.Pool.diverges_closed_iff_divAtRev),
    (`SSA.SC.Pool.exitsTo_closed_iff, ``SSA.Pool.exitsTo_closed_iffRev),
    (`SSA.SC.Pool.exitsTo_closed_iff_ends, ``SSA.Pool.exitsTo_closed_iff_endsRev),
    (`SSA.SC.Pool.exitsTo_closed_of_showsFin, ``SSA.Pool.exitsTo_closed_of_showsFinRev),
    (`SSA.SC.Pool.fork_until, ``SSA.Pool.fork_untilRev),
    (`SSA.SC.Pool.frame_reach, ``SSA.Pool.frame_reachRev),
    (`SSA.SC.Pool.frame_sim, ``SSA.Pool.frame_simRev),
    (`SSA.SC.Pool.goodQ_one, ``SSA.Pool.goodQ_oneD16),
    (`SSA.SC.Pool.good_one_of_safeD, ``SSA.Pool.good_one_of_safeDRev),
    (`SSA.SC.Pool.guess_sim_gone, ``SSA.Pool.guess_sim_goneD16),
    (`SSA.SC.Pool.infs_loop, ``SSA.Pool.infs_loopD16),
    (`SSA.SC.Pool.kept_one, ``SSA.Pool.kept_oneD16),
    (`SSA.SC.Pool.loop_prefix, ``SSA.Pool.loop_prefixD16),
    (`SSA.SC.Pool.nd_sreach, ``SSA.Pool.nd_sreachRev),
    (`SSA.SC.Pool.out_exits_closed_of_showsFin, ``SSA.Pool.out_exits_closed_of_showsFinRev),
    (`SSA.SC.Pool.prel_single, ``SSA.Pool.prel_singleD16),
    (`SSA.SC.Pool.replace_div, ``SSA.Pool.replace_divRev),
    (`SSA.SC.Pool.replace_ends, ``SSA.Pool.replace_endsRev),
    (`SSA.SC.Pool.replace_infs, ``SSA.Pool.replace_infsRev),
    (`SSA.SC.Pool.replace_reach, ``SSA.Pool.replace_reachRev),
    (`SSA.SC.Pool.resume_split, ``SSA.Pool.resume_splitRev),
    (`SSA.SC.Pool.resume_split_b, ``SSA.Pool.resume_split_bRev),
    (`SSA.SC.Pool.safeD_dagger_lift, ``SSA.Pool.safeD_dagger_liftRev),
    (`SSA.SC.Pool.safeD_inl, ``SSA.Pool.safeD_inlRev),
    (`SSA.SC.Pool.safeD_not_faults, ``SSA.Pool.safeD_not_faultsRev),
    (`SSA.SC.Pool.safeD_op_gives, ``SSA.Pool.safeD_op_givesRev),
    (`SSA.SC.Pool.safeD_rounds, ``SSA.Pool.safeD_roundsRev),
    (`SSA.SC.Pool.seq_div, ``SSA.Pool.seq_divRev),
    (`SSA.SC.Pool.seq_ends, ``SSA.Pool.seq_endsRev),
    (`SSA.SC.Pool.seq_infs, ``SSA.Pool.seq_infsRev),
    (`SSA.SC.Pool.seq_reach, ``SSA.Pool.seq_reachRev),
    (`SSA.SC.Pool.seq_start, ``SSA.Pool.seq_startRev),
    (`SSA.SC.Pool.showsFin_dagger, ``SSA.Pool.showsFin_daggerRev),
    (`SSA.SC.Pool.showsFin_dagger_equiv, ``SSA.Pool.showsFin_dagger_equivRev),
    (`SSA.SC.Pool.showsFin_unif, ``SSA.Pool.showsFin_unifRev),
    (`SSA.SC.Pool.showsFin_unif', ``SSA.Pool.showsFin_unifRev'),
    (`SSA.SC.Pool.showsFin_unif_equiv, ``SSA.Pool.showsFin_unif_equivRev),
    (`SSA.SC.Pool.split_brel, ``SSA.Pool.split_brelD16),
    (`SSA.SC.Pool.split_fits, ``SSA.Pool.split_fitsD16),
    (`SSA.SC.Pool.split_frel, ``SSA.Pool.split_frelD16),
    (`SSA.SC.Pool.split_side, ``SSA.Pool.split_sideD16),
    (`SSA.SC.Pool.split_sim, ``SSA.Pool.split_simRev),
    (`SSA.SC.Pool.supports_ret_self, ``SSA.Pool.supports_ret_selfD16),
    (`SSA.SC.Pool.sync_until, ``SSA.Pool.sync_untilRev),
    (`SSA.SC.Pool.unframe_reach, ``SSA.Pool.unframe_reachRev),
    (`SSA.SC.Pool.unframe_sim, ``SSA.Pool.unframe_simRev),
    (`SSA.SC.PoolEqAt, ``SSA.Ref.PoolEqAt9BA),
    (`SSA.SC.PoolRel, ``SSA.Ref.PoolRelD16),
    (`SSA.SC.RelAt, ``SSA.Ref.RelAtD16),
    (`SSA.SC.SafeAt, ``SSA.Ref.SafeAtD16),
    (`SSA.SC.Std.BodyIn, ``SSA.Std.BodyInD16),
    (`SSA.SC.Std.SEOp, ``SSA.Std.SEOpD16),
    (`SSA.SC.Std.actFx, ``SSA.Std.actFxD16),
    (`SSA.SC.Std.act_alloc, ``SSA.Std.act_allocD16),
    (`SSA.SC.Std.act_free, ``SSA.Std.act_freeD16),
    (`SSA.SC.Std.act_read, ``SSA.Std.act_readD16),
    (`SSA.SC.Std.act_write, ``SSA.Std.act_writeD16),
    (`SSA.SC.Std.agreeAt_ax, ``SSA.Std.agreeAt_ax9BA),
    (`SSA.SC.Std.agreeNom_alloc_free, ``SSA.Std.agreeNom_alloc_freeD16),
    (`SSA.SC.Std.agreeNom_alloc_write, ``SSA.Std.agreeNom_alloc_writeD16),
    (`SSA.SC.Std.agreeNom_commute, ``SSA.Std.agreeNom_commuteD16),
    (`SSA.SC.Std.agreeNom_read, ``SSA.Std.agreeNom_readD16),
    (`SSA.SC.Std.agreeNom_write_free, ``SSA.Std.agreeNom_write_freeD16),
    (`SSA.SC.Std.agreeNom_write_same, ``SSA.Std.agreeNom_write_sameD16),
    (`SSA.SC.Std.agreeNom_write_write, ``SSA.Std.agreeNom_write_writeD16),
    (`SSA.SC.Std.allocA, ``SSA.Std.allocAD16),
    (`SSA.SC.Std.allocSpec, ``SSA.Std.allocSpecD16),
    (`SSA.SC.Std.allocSpec_valid, ``SSA.Std.allocSpec_validD16),
    (`SSA.SC.Std.allocT, ``SSA.Std.allocTD16),
    (`SSA.SC.Std.alloc_mem, ``SSA.Std.alloc_memD16),
    (`SSA.SC.Std.alloc_ne_none, ``SSA.Std.alloc_ne_noneD16),
    (`SSA.SC.Std.alloc_nonempty, ``SSA.Std.alloc_nonemptyD16),
    (`SSA.SC.Std.alloc_postAt_num, ``SSA.Std.alloc_postAt_numD16),
    (`SSA.SC.Std.alloc_preAt, ``SSA.Std.alloc_preAtD16),
    (`SSA.SC.Std.asig, ``SSA.Std.asigD16),
    (`SSA.SC.Std.ax, ``SSA.Std.ax9BA),
    (`SSA.SC.Std.ax_frameClosed, ``SSA.Std.ax_frameClosed9BA),
    (`SSA.SC.Std.ax_substClosed, ``SSA.Std.ax_substClosed9BA),
    (`SSA.SC.Std.bind_unit, ``SSA.Std.bind_unitD16),
    (`SSA.SC.Std.cDer_iff_noFrame, ``SSA.Std.cDer_iff_noFrame9BA),
    (`SSA.SC.Std.cDer_subst, ``SSA.Std.cDer_subst9BA),
    (`SSA.SC.Std.cDer_wk, ``SSA.Std.cDer_wk9BA),
    (`SSA.SC.Std.detSound_teqEq, ``SSA.Std.detSound_teqEq9BA),
    (`SSA.SC.Std.deterministic_alloc, ``SSA.Std.deterministic_allocD16),
    (`SSA.SC.Std.deterministic_free, ``SSA.Std.deterministic_freeD16),
    (`SSA.SC.Std.deterministic_read, ``SSA.Std.deterministic_readD16),
    (`SSA.SC.Std.deterministic_write, ``SSA.Std.deterministic_writeD16),
    (`SSA.SC.Std.eff, ``SSA.Std.eff9BA),
    (`SSA.SC.Std.effSem, ``SSA.Std.effSemD16),
    (`SSA.SC.Std.eff_fx, ``SSA.Std.eff_fx9BA),
    (`SSA.SC.Std.entails_substS_star_top, ``SSA.Std.entails_substS_star_topD16),
    (`SSA.SC.Std.equivariant, ``SSA.Std.equivariantD16),
    (`SSA.SC.Std.exit7, ``SSA.Std.exit79BA),
    (`SSA.SC.Std.exit7_der, ``SSA.Std.exit7_der9BA),
    (`SSA.SC.Std.fml_emp_assn, ``SSA.Std.fml_emp_assnD16),
    (`SSA.SC.Std.fml_hdl_assn, ``SSA.Std.fml_hdl_assnD16),
    (`SSA.SC.Std.fml_lock_assn, ``SSA.Std.fml_lock_assnD16),
    (`SSA.SC.Std.fml_ptAny_assn, ``SSA.Std.fml_ptAny_assnD16),
    (`SSA.SC.Std.fml_pt_assn, ``SSA.Std.fml_pt_assnD16),
    (`SSA.SC.Std.fml_star_assn, ``SSA.Std.fml_star_assnD16),
    (`SSA.SC.Std.freeA, ``SSA.Std.freeAD16),
    (`SSA.SC.Std.freeExit, ``SSA.Std.freeExit9BA),
    (`SSA.SC.Std.freeExitV, ``SSA.Std.freeExitV9BA),
    (`SSA.SC.Std.freeExitV_subst, ``SSA.Std.freeExitV_subst9BA),
    (`SSA.SC.Std.freeExit_der, ``SSA.Std.freeExit_der9BA),
    (`SSA.SC.Std.freeSpec, ``SSA.Std.freeSpecD16),
    (`SSA.SC.Std.freeSpec_valid, ``SSA.Std.freeSpec_validD16),
    (`SSA.SC.Std.freeT, ``SSA.Std.freeTD16),
    (`SSA.SC.Std.free_mem, ``SSA.Std.free_memD16),
    (`SSA.SC.Std.free_ne_none, ``SSA.Std.free_ne_noneD16),
    (`SSA.SC.Std.free_ne_none_of, ``SSA.Std.free_ne_none_ofD16),
    (`SSA.SC.Std.free_nonempty, ``SSA.Std.free_nonemptyD16),
    (`SSA.SC.Std.free_postAt, ``SSA.Std.free_postAtD16),
    (`SSA.SC.Std.free_preAt, ``SSA.Std.free_preAtD16),
    (`SSA.SC.Std.funSupports_ret, ``SSA.Std.funSupports_retD16),
    (`SSA.SC.Std.instNonemptyFmlHeapThr, ``SSA.Std.instNonemptyFmlHeapThrD16),
    (`SSA.SC.Std.isNum, ``SSA.Std.isNumD16),
    (`SSA.SC.Std.isNum_wk, ``SSA.Std.isNum_wkD16),
    (`SSA.SC.Std.keepsEffAt_teqEq_det, ``SSA.Std.keepsEffAt_teqEq_detD16),
    (`SSA.SC.Std.keepsEffAt_teqEq_nb, ``SSA.Std.keepsEffAt_teqEq_nbD16),
    (`SSA.SC.Std.keepsEffAt_teqEq_ro, ``SSA.Std.keepsEffAt_teqEq_roD16),
    (`SSA.SC.Std.keepsEff_teqEq, ``SSA.Std.keepsEff_teqEqD16),
    (`SSA.SC.Std.localAct, ``SSA.Std.localActD16),
    (`SSA.SC.Std.localAct_alloc, ``SSA.Std.localAct_allocD16),
    (`SSA.SC.Std.localAct_free, ``SSA.Std.localAct_freeD16),
    (`SSA.SC.Std.localAct_read, ``SSA.Std.localAct_readD16),
    (`SSA.SC.Std.localAct_write, ``SSA.Std.localAct_writeD16),
    (`SSA.SC.Std.lty7, ``SSA.Std.lty7D16),
    (`SSA.SC.Std.mach, ``SSA.Std.machD16),
    (`SSA.SC.Std.mem_isNum, ``SSA.Std.mem_isNumD16),
    (`SSA.SC.Std.mem_of_val, ``SSA.Std.mem_of_valD16),
    (`SSA.SC.Std.mem_pt, ``SSA.Std.mem_ptD16),
    (`SSA.SC.Std.mem_ptAny, ``SSA.Std.mem_ptAnyD16),
    (`SSA.SC.Std.mid7, ``SSA.Std.mid7D16),
    (`SSA.SC.Std.model, ``SSA.Std.modelD16),
    (`SSA.SC.Std.mt_equivariant, ``SSA.Std.mt_equivariantD16),
    (`SSA.SC.Std.mt_noInvent, ``SSA.Std.mt_noInventD16),
    (`SSA.SC.Std.mt_step, ``SSA.Std.mt_stepD16),
    (`SSA.SC.Std.noEqEffect_of_isEq, ``SSA.Std.noEqEffect_of_isEqD16),
    (`SSA.SC.Std.noInvent, ``SSA.Std.noInventD16),
    (`SSA.SC.Std.not_readOnly_alloc, ``SSA.Std.not_readOnly_allocD16),
    (`SSA.SC.Std.numT, ``SSA.Std.numTD16),
    (`SSA.SC.Std.poolBridge_std, ``SSA.Std.poolBridge_stdD16),
    (`SSA.SC.Std.poolDaggerLe_std, ``SSA.Std.poolDaggerLe_stdD16),
    (`SSA.SC.Std.poolEq, ``SSA.Std.poolEqD16),
    (`SSA.SC.Std.poolEqAt_ax, ``SSA.Std.poolEqAt_ax9BA),
    (`SSA.SC.Std.poolRoLaws_proved, ``SSA.Std.poolRoLaws_proved9BA),
    (`SSA.SC.Std.poolThreadLaws_std, ``SSA.Std.poolThreadLaws_std9BA),
    (`SSA.SC.Std.pop, ``SSA.Std.popD16),
    (`SSA.SC.Std.pop_smul, ``SSA.Std.pop_smulD16),
    (`SSA.SC.Std.post7, ``SSA.Std.post7D16),
    (`SSA.SC.Std.prog3, ``SSA.Std.prog39BA),
    (`SSA.SC.Std.prog3', ``SSA.Std.prog3'9BA),
    (`SSA.SC.Std.prog3'_der, ``SSA.Std.prog3'_der9BA),
    (`SSA.SC.Std.prog3_ctxEq, ``SSA.Std.prog3_ctxEq9BA),
    (`SSA.SC.Std.prog3_eq, ``SSA.Std.prog3_eq9BA),
    (`SSA.SC.Std.prog3_exits_ctx, ``SSA.Std.prog3_exits_ctx9BA),
    (`SSA.SC.Std.prog3_out_ctx, ``SSA.Std.prog3_out_ctx9BA),
    (`SSA.SC.Std.prog3_pool_proved, ``SSA.Std.prog3_pool_proved9BA),
    (`SSA.SC.Std.prog3_teq, ``SSA.Std.prog3_teq9BA),
    (`SSA.SC.Std.pt, ``SSA.Std.ptD16),
    (`SSA.SC.Std.ptAny, ``SSA.Std.ptAnyD16),
    (`SSA.SC.Std.ptAny_eq_ex, ``SSA.Std.ptAny_eq_exD16),
    (`SSA.SC.Std.ptAny_substS, ``SSA.Std.ptAny_substSD16),
    (`SSA.SC.Std.ptAny_wk, ``SSA.Std.ptAny_wkD16),
    (`SSA.SC.Std.pt_entails_ptAny, ``SSA.Std.pt_entails_ptAnyD16),
    (`SSA.SC.Std.pt_substS, ``SSA.Std.pt_substSD16),
    (`SSA.SC.Std.pt_wk_num, ``SSA.Std.pt_wk_numD16),
    (`SSA.SC.Std.pt_wk_var, ``SSA.Std.pt_wk_varD16),
    (`SSA.SC.Std.readA, ``SSA.Std.readAD16),
    (`SSA.SC.Std.readFree, ``SSA.Std.readFree9BA),
    (`SSA.SC.Std.readFree_der, ``SSA.Std.readFree_der9BA),
    (`SSA.SC.Std.readOnly_read, ``SSA.Std.readOnly_readD16),
    (`SSA.SC.Std.readSpec, ``SSA.Std.readSpecD16),
    (`SSA.SC.Std.readSpec_valid, ``SSA.Std.readSpec_validD16),
    (`SSA.SC.Std.readT, ``SSA.Std.readTD16),
    (`SSA.SC.Std.read_mem, ``SSA.Std.read_memD16),
    (`SSA.SC.Std.read_ne_none, ``SSA.Std.read_ne_noneD16),
    (`SSA.SC.Std.read_ne_none_of, ``SSA.Std.read_ne_none_ofD16),
    (`SSA.SC.Std.read_nonempty, ``SSA.Std.read_nonemptyD16),
    (`SSA.SC.Std.read_postAt, ``SSA.Std.read_postAtD16),
    (`SSA.SC.Std.read_postAt_num, ``SSA.Std.read_postAt_numD16),
    (`SSA.SC.Std.read_preAt, ``SSA.Std.read_preAtD16),
    (`SSA.SC.Std.refNom_free_stuck, ``SSA.Std.refNom_free_stuckD16),
    (`SSA.SC.Std.returns_alloc_free, ``SSA.Std.returns_alloc_freeD16),
    (`SSA.SC.Std.sat_poolEq_inner_proved, ``SSA.Std.sat_poolEq_inner_proved9BA),
    (`SSA.SC.Std.sat_poolEq_of_thr, ``SSA.Std.sat_poolEq_of_thr9BA),
    (`SSA.SC.Std.sat_poolEq_proved, ``SSA.Std.sat_poolEq_proved9BA),
    (`SSA.SC.Std.sat_teqEq_inner, ``SSA.Std.sat_teqEq_inner9BA),
    (`SSA.SC.Std.sig, ``SSA.Std.sigD16),
    (`SSA.SC.Std.specs, ``SSA.Std.specsD16),
    (`SSA.SC.Std.specs_valid, ``SSA.Std.specs_validD16),
    (`SSA.SC.Std.ssubst_eqLab, ``SSA.Std.ssubst_eqLab9BA),
    (`SSA.SC.Std.ssubst_eqReg, ``SSA.Std.ssubst_eqReg9BA),
    (`SSA.SC.Std.ssubst_lab, ``SSA.Std.ssubst_lab9BA),
    (`SSA.SC.Std.ssubst_reg, ``SSA.Std.ssubst_reg9BA),
    (`SSA.SC.Std.step, ``SSA.Std.stepD16),
    (`SSA.SC.Std.step_alloc, ``SSA.Std.step_allocD16),
    (`SSA.SC.Std.step_alloc_eq, ``SSA.Std.step_alloc_eqD16),
    (`SSA.SC.Std.step_alloc_iff, ``SSA.Std.step_alloc_iffD16),
    (`SSA.SC.Std.step_free, ``SSA.Std.step_freeD16),
    (`SSA.SC.Std.step_free_iff, ``SSA.Std.step_free_iffD16),
    (`SSA.SC.Std.step_nonempty, ``SSA.Std.step_nonemptyD16),
    (`SSA.SC.Std.step_read, ``SSA.Std.step_readD16),
    (`SSA.SC.Std.step_read_eq, ``SSA.Std.step_read_eqD16),
    (`SSA.SC.Std.step_read_iff, ``SSA.Std.step_read_iffD16),
    (`SSA.SC.Std.step_write, ``SSA.Std.step_writeD16),
    (`SSA.SC.Std.step_write_iff, ``SSA.Std.step_write_iffD16),
    (`SSA.SC.Std.supp_alloc, ``SSA.Std.supp_allocD16),
    (`SSA.SC.Std.supp_allocA, ``SSA.Std.supp_allocAD16),
    (`SSA.SC.Std.supp_freeA, ``SSA.Std.supp_freeAD16),
    (`SSA.SC.Std.supp_freeA_subset, ``SSA.Std.supp_freeA_subsetD16),
    (`SSA.SC.Std.supp_readA, ``SSA.Std.supp_readAD16),
    (`SSA.SC.Std.supp_writeA, ``SSA.Std.supp_writeAD16),
    (`SSA.SC.Std.supp_writeA_subset, ``SSA.Std.supp_writeA_subsetD16),
    (`SSA.SC.Std.supports_actD, ``SSA.Std.supports_actDD16),
    (`SSA.SC.Std.supports_bind', ``SSA.Std.supports_bind'D16),
    (`SSA.SC.Std.supports_freeT, ``SSA.Std.supports_freeTD16),
    (`SSA.SC.Std.supports_writeD, ``SSA.Std.supports_writeDD16),
    (`SSA.SC.Std.supports_writeT, ``SSA.Std.supports_writeTD16),
    (`SSA.SC.Std.teqAt_ax, ``SSA.Std.teqAt_ax9BA),
    (`SSA.SC.Std.teqAt_plug_std, ``SSA.Std.teqAt_plug_std9BA),
    (`SSA.SC.Std.teqEq, ``SSA.Std.teqEqD16),
    (`SSA.SC.Std.thr, ``SSA.Std.thrD16),
    (`SSA.SC.Std.thr_noHeld, ``SSA.Std.thr_noHeldD16),
    (`SSA.SC.Std.thr_precise, ``SSA.Std.thr_preciseD16),
    (`SSA.SC.Std.tm_subst_pair, ``SSA.Std.tm_subst_pairD16),
    (`SSA.SC.Std.unif_teqEq, ``SSA.Std.unif_teqEqD16),
    (`SSA.SC.Std.val_numT, ``SSA.Std.val_numTD16),
    (`SSA.SC.Std.val_of_pt, ``SSA.Std.val_of_ptD16),
    (`SSA.SC.Std.val_pair, ``SSA.Std.val_pairD16),
    (`SSA.SC.Std.val_var_s, ``SSA.Std.val_var_sD16),
    (`SSA.SC.Std.val_var_z, ``SSA.Std.val_var_zD16),
    (`SSA.SC.Std.valid_imp, ``SSA.Std.valid_impD16),
    (`SSA.SC.Std.writeA, ``SSA.Std.writeAD16),
    (`SSA.SC.Std.writeSpec, ``SSA.Std.writeSpecD16),
    (`SSA.SC.Std.writeSpec_valid, ``SSA.Std.writeSpec_validD16),
    (`SSA.SC.Std.writeT, ``SSA.Std.writeTD16),
    (`SSA.SC.Std.write_mem, ``SSA.Std.write_memD16),
    (`SSA.SC.Std.write_ne_none, ``SSA.Std.write_ne_noneD16),
    (`SSA.SC.Std.write_ne_none_of, ``SSA.Std.write_ne_none_ofD16),
    (`SSA.SC.Std.write_nonempty, ``SSA.Std.write_nonemptyD16),
    (`SSA.SC.Std.write_postAt, ``SSA.Std.write_postAtD16),
    (`SSA.SC.Std.write_preAt, ``SSA.Std.write_preAtD16),
    (`SSA.SC.Std.write_stay, ``SSA.Std.write_stayD16),
    (`SSA.SC.TEqAt, ``SSA.Ref.TEqAt9BA),
    (`SSA.SC.TEqMono, ``SSA.Ref.TEqMonoD16),
    (`SSA.SC.regHoles, ``SSA.Ref.regHolesD16)]
  let mut env ← getEnv
  for (name, target) in names do
    if env.contains name || (getAliases env name false).any (· != target) then
      throwError "Conflicting alias {name} for {target}"
    env := addAlias (env.registerNamespace name.getPrefix) name target
  setEnv env
