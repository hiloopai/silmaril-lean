module

public import Silmaril.SSA.KrishnaswamiRunOrder.Std.EqPoolThr.Thms
import Batteries.Tactic.Alias

/-!
# Neel Krishnaswami’s names for the two pool orders

In *ssa-v2* at `40205948d21147ae5b2b42aff969102051e0c930`, plain pool names
refer to runs. The suffix `S` marks the four-clause order. All proofs and
records are shared with earlier imports. For source paths and hypotheses
see `docs/ssa/ssa-v2/krishnaswami-pool-orders.md`.
-/

@[expose] public section

namespace SSA.PoolOrders

namespace Ref

abbrev PoolEqT := @SSA.Designated.Ref.PoolEqRT
abbrev PoolEqTS := @SSA.Designated.Ref.PoolEqT
abbrev PoolRoLaws := @SSA.Designated.Ref.PoolRoLawsR
abbrev PoolRoLawsS := @SSA.Designated.Ref.PoolRoLaws
abbrev PoolThreadLaws := @SSA.Designated.Ref.PoolThreadLawsR
abbrev PoolThreadLawsS := @SSA.RunOrder.Ref.PoolThreadLaws
alias ceqReg_ofPoolS_iff := SSA.Designated.Ref.ceqReg_ofPool_iff
alias ceqReg_poolS_iff := SSA.Designated.Ref.ceqReg_pool_iff
alias ceqReg_poolS_iff_le := SSA.Designated.Ref.ceqReg_pool_iff_le
alias ceqReg_poolS_le_iff := SSA.Designated.Ref.ceqReg_pool_le_iff
alias ceqReg_poolS_le_iff' := SSA.Designated.Ref.ceqReg_pool_le_iff'
alias ceqReg_poolS_of_pool := SSA.Designated.Ref.ceqReg_pool_of_poolR
alias ceqReg_pool_iff := SSA.Designated.Ref.ceqReg_poolR_iff
alias ceqReg_pool_iff_le := SSA.Designated.Ref.ceqReg_poolR_iff_le
alias ceqReg_pool_le_iff := SSA.Designated.Ref.ceqReg_poolR_le_iff
alias ceqReg_pool_le_iff' := SSA.Designated.Ref.ceqReg_poolR_le_iff'
alias hIn_ofPool := SSA.RunOrder.Ref.hIn_ofPoolR
alias hIn_ofPoolS := SSA.RunOrder.Ref.hIn_ofPool
alias poolEqAtS_iff_le := SSA.Designated.Ref.poolEqAt_iff_le
alias poolEqAtS_observe := SSA.Designated.Ref.poolEqAt_observe
alias poolEqAtS_observeDiscard := SSA.Designated.Ref.poolEqAt_observeDiscard
alias poolEqAtS_of := SSA.Designated.Ref.poolEqAt_of
alias poolEqAt_iff_le := SSA.Designated.Ref.poolEqAtR_iff_le
alias poolEqAt_law := SSA.RunOrder.Ref.poolEqAtR_law
alias poolEqAt_observe := SSA.Designated.Ref.poolEqAtR_observe
alias poolEqAt_observeDiscard := SSA.Designated.Ref.poolEqAtR_observeDiscard
alias poolEqAt_of := SSA.Designated.Ref.poolEqAtR_of
alias poolEqAt_ofLaws := SSA.RunOrder.Ref.poolEqAtR_ofLaws
alias poolLawS_acquireRelease := SSA.Designated.Ref.poolLaw_acquireRelease
alias poolLawS_detachAcquire := SSA.Designated.Ref.poolLaw_detachAcquire
alias poolLawS_detachDestroy := SSA.Designated.Ref.poolLaw_detachDestroy
alias poolLawS_detachDetach := SSA.Designated.Ref.poolLaw_detachDetach
alias poolLawS_detachFork := SSA.Designated.Ref.poolLaw_detachFork
alias poolLawS_detachJoin := SSA.Designated.Ref.poolLaw_detachJoin
alias poolLawS_detachNewlock := SSA.Designated.Ref.poolLaw_detachNewlock
alias poolLawS_detachRelease := SSA.Designated.Ref.poolLaw_detachRelease
alias poolLawS_forkFirst := SSA.Designated.Ref.poolLaw_forkFirst
alias poolLawS_forkFork := SSA.Designated.Ref.poolLaw_forkFork
alias poolLawS_forkJoin := SSA.Designated.Ref.poolLaw_forkJoin
alias poolLawS_forkPast := SSA.Designated.Ref.poolLaw_forkPast
alias poolLawS_joinJoin := SSA.Designated.Ref.poolLaw_joinJoin
alias poolLawS_newlockDestroy := SSA.Designated.Ref.poolLaw_newlockDestroy
alias poolLaw_acquireRelease := SSA.Designated.Ref.poolLawR_acquireRelease
alias poolLaw_detachAcquire := SSA.Designated.Ref.poolLawR_detachAcquire
alias poolLaw_detachDestroy := SSA.Designated.Ref.poolLawR_detachDestroy
alias poolLaw_detachDetach := SSA.Designated.Ref.poolLawR_detachDetach
alias poolLaw_detachFork := SSA.Designated.Ref.poolLawR_detachFork
alias poolLaw_detachJoin := SSA.Designated.Ref.poolLawR_detachJoin
alias poolLaw_detachNewlock := SSA.Designated.Ref.poolLawR_detachNewlock
alias poolLaw_detachRelease := SSA.Designated.Ref.poolLawR_detachRelease
alias poolLaw_forkFirst := SSA.Designated.Ref.poolLawR_forkFirst
alias poolLaw_forkFork := SSA.Designated.Ref.poolLawR_forkFork
alias poolLaw_forkJoin := SSA.Designated.Ref.poolLawR_forkJoin
alias poolLaw_forkPast := SSA.Designated.Ref.poolLawR_forkPast
alias poolLaw_joinJoin := SSA.Designated.Ref.poolLawR_joinJoin
alias poolLaw_newlockDestroy := SSA.Designated.Ref.poolLawR_newlockDestroy
alias poolLeAtS_choice_left := SSA.Designated.Ref.poolLeAt_choice_left
alias poolLeAtS_choice_right := SSA.Designated.Ref.poolLeAt_choice_right
alias poolLeAt_choice_left := SSA.Designated.Ref.poolLeAtR_choice_left
alias poolLeAt_choice_right := SSA.Designated.Ref.poolLeAtR_choice_right
alias poolRoLaws := SSA.Designated.Ref.poolRoLawsR
alias poolRoLawsS := SSA.Designated.Ref.poolRoLaws
alias poolThreadLaws := SSA.Designated.Ref.poolThreadLawsR
alias poolThreadLawsS := SSA.RunOrder.Ref.poolThreadLaws
alias sat_ofPool := SSA.RunOrder.Ref.sat_ofPoolR
alias sat_ofPoolS := SSA.RunOrder.Ref.sat_ofPool
alias sat_ofPoolS_iff := SSA.RunOrder.Ref.sat_ofPool_iff
alias sat_ofPoolS_inner := SSA.RunOrder.Ref.sat_ofPool_inner
alias sat_ofPoolS_of_thr := SSA.RunOrder.Ref.sat_ofPool_of_thr
alias sat_ofPool_inner := SSA.RunOrder.Ref.sat_ofPoolR_inner
alias sat_poolS_iff := SSA.RunOrder.Ref.sat_pool_iff
alias sat_pool_iff := SSA.RunOrder.Ref.sat_poolR_iff

end Ref

namespace Ref.CCtxDer

alias out_eq_of_eq_thr := SSA.RunOrder.Ref.CCtxDer.out_eq_of_eq_thrR
alias out_eq_of_eq_thrS := SSA.RunOrder.Ref.CCtxDer.out_eq_of_eq_thr
alias out_eq_of_poolEqAtS := SSA.RunOrder.Ref.CCtxDer.out_eq_of_poolEqAt
alias out_er_eq_of_eq_thr := SSA.RunOrder.Ref.CCtxDer.out_er_eq_of_eq_thrR
alias out_er_eq_of_eq_thrS := SSA.RunOrder.Ref.CCtxDer.out_er_eq_of_eq_thr
alias pool_plug_of_eq_thr := SSA.RunOrder.Ref.CCtxDer.poolR_plug_of_eq_thr

end Ref.CCtxDer

namespace Ref.CDerOn

alias ctxEqAt_thr := SSA.RunOrder.Ref.CDerOn.ctxEqAt_thrR
alias ctxEqAt_thrS := SSA.RunOrder.Ref.CDerOn.ctxEqAt_thr
alias ctxEq_thr := SSA.RunOrder.Ref.CDerOn.ctxEq_thrR
alias ctxEq_thrS := SSA.RunOrder.Ref.CDerOn.ctxEq_thr
alias eq_sound_poolS_inner := SSA.RunOrder.Ref.CDerOn.eq_sound_pool_inner
alias eq_sound_poolS_thr := SSA.RunOrder.Ref.CDerOn.eq_sound_pool_thr
alias eq_sound_pool_inner := SSA.RunOrder.Ref.CDerOn.eq_sound_poolR_inner
alias eq_sound_pool_thr := SSA.RunOrder.Ref.CDerOn.eq_sound_poolR_thr
alias poolEqAtS_inner := SSA.RunOrder.Ref.CDerOn.poolEqAt_inner
alias poolEqAt_inner := SSA.RunOrder.Ref.CDerOn.poolEqAtR_inner
alias poolEqAt_thr := SSA.RunOrder.Ref.CDerOn.poolEqAtR_thr
alias sem_pool := SSA.RunOrder.Ref.CDerOn.sem_poolR
alias sem_poolS := SSA.RunOrder.Ref.CDerOn.sem_pool

end Ref.CDerOn

namespace Ref.CEq

alias ctxEq_thrS := SSA.RunOrder.Ref.CEq.ctxEq_thr

end Ref.CEq

namespace Ref.CEqJ

alias holds_poolS_of_teq := SSA.Designated.Ref.CEqJ.holds_pool_of_teq
alias holds_pool_of_teq := SSA.Designated.Ref.CEqJ.holds_poolR_of_teq

end Ref.CEqJ

namespace Ref.PoolRoLaws

export SSA.Designated.Ref.PoolRoLawsR (commuteRo discard duplicate mk rec)

end Ref.PoolRoLaws

namespace Ref.PoolRoLawsS

export SSA.Designated.Ref.PoolRoLaws (commuteRo discard duplicate mk rec)

end Ref.PoolRoLawsS

namespace Ref.PoolThreadLaws

export SSA.Designated.Ref.PoolThreadLawsR (acquireRelease detachAcquire detachDestroy
  detachDetach detachFork detachJoin detachNewlock detachRelease forkFirst forkFork forkJoin
  forkPast joinJoin mk newlockDestroy rec)

end Ref.PoolThreadLaws

namespace Ref.PoolThreadLawsS

export SSA.RunOrder.Ref.PoolThreadLaws (acquireRelease detachAcquire detachDestroy detachDetach
  detachFork detachJoin detachNewlock detachRelease forkFirst forkFork forkJoin forkPast
  joinJoin mk newlockDestroy rec)

end Ref.PoolThreadLawsS

namespace SC

abbrev PoolEqAt := @SSA.Designated.SC.PoolEqAtR
abbrev PoolEqAtS := @SSA.Designated.SC.PoolEqAt
abbrev PoolLeAt := @SSA.Designated.SC.PoolLeAtR
abbrev PoolLeAtS := @SSA.Designated.SC.PoolLeAt
abbrev PoolRel := @SSA.Designated.SC.PoolRelR
abbrev PoolRelS := @SSA.Designated.SC.PoolRel

end SC

namespace SC.AgreeAt

alias poolEqAt := SSA.Designated.SC.AgreeAt.poolEqAtR
alias poolEqAtS := SSA.Designated.SC.AgreeAt.poolEqAt

end SC.AgreeAt

namespace SC.CEqLab

alias fixUnif_pool := SSA.Designated.SC.CEqLab.fixUnif_poolR
alias fixUnif_poolS := SSA.Designated.SC.CEqLab.fixUnif_pool

end SC.CEqLab

namespace SC.EqSem

abbrev ofPoolS := @SSA.Designated.SC.EqSem.ofPool
abbrev pool := @SSA.Designated.SC.EqSem.poolR
abbrev poolS := @SSA.Designated.SC.EqSem.pool
alias poolS_unifN := SSA.Designated.SC.EqSem.pool_unifN
alias pool_unifN := SSA.Designated.SC.EqSem.poolR_unifN

end SC.EqSem

namespace SC.PoolEqAt

alias commuteRo := SSA.Designated.SC.PoolEqAtR.commuteRo
alias ctxEqR := SSA.Designated.SC.PoolEqAtR.ctxEqR
alias discard := SSA.Designated.SC.PoolEqAtR.discard
alias duplicate := SSA.Designated.SC.PoolEqAtR.duplicate
alias equivR := SSA.Designated.SC.PoolEqAtR.equivR
alias poolEqAtS := SSA.Designated.SC.PoolEqAtR.poolEqAt

end SC.PoolEqAt

namespace SC.PoolEqAtS

alias commuteRo := SSA.Designated.SC.PoolEqAt.commuteRo
alias ctxEq := SSA.Designated.SC.PoolEqAt.ctxEq
alias discard := SSA.Designated.SC.PoolEqAt.discard
alias duplicate := SSA.Designated.SC.PoolEqAt.duplicate
alias equiv := SSA.Designated.SC.PoolEqAt.equiv
alias out_eq := SSA.Designated.SC.PoolEqAt.out_eq

end SC.PoolEqAtS

namespace SC.PoolLeAt

alias choice := SSA.Designated.SC.PoolLeAtR.choice
alias leR := SSA.Designated.SC.PoolLeAtR.leR
alias poolLeAtS := SSA.Designated.SC.PoolLeAtR.poolLeAt
alias refl := SSA.Designated.SC.PoolLeAtR.refl
alias trans := SSA.Designated.SC.PoolLeAtR.trans

end SC.PoolLeAt

namespace SC.PoolLeAtS

alias choice := SSA.Designated.SC.PoolLeAt.choice
alias le := SSA.Designated.SC.PoolLeAt.le
alias refl := SSA.Designated.SC.PoolLeAt.refl
alias trans := SSA.Designated.SC.PoolLeAt.trans

end SC.PoolLeAtS

namespace SC.PoolRel

alias bind := SSA.Designated.SC.PoolRelR.bind
alias dagger := SSA.Designated.SC.PoolRelR.dagger
alias forget := SSA.Designated.SC.PoolRelR.forget
alias fork := SSA.Designated.SC.PoolRelR.fork
alias frame := SSA.Designated.SC.PoolRelR.frame
alias poolRelS := SSA.Designated.SC.PoolRelR.poolRel
alias refl := SSA.Designated.SC.PoolRelR.refl
alias safe := SSA.Designated.SC.PoolRelR.safe
alias symm := SSA.Designated.SC.PoolRelR.symm
alias trans := SSA.Designated.SC.PoolRelR.trans

end SC.PoolRel

namespace SC.PoolRelS

alias bind := SSA.Designated.SC.PoolRel.bind
alias dagger := SSA.Designated.SC.PoolRel.dagger
alias forget := SSA.Designated.SC.PoolRel.forget
alias fork := SSA.Designated.SC.PoolRel.fork
alias frame := SSA.Designated.SC.PoolRel.frame
alias refl := SSA.Designated.SC.PoolRel.refl
alias safe := SSA.Designated.SC.PoolRel.safe
alias symm := SSA.Designated.SC.PoolRel.symm
alias trans := SSA.Designated.SC.PoolRel.trans

end SC.PoolRelS

namespace SC.Std

alias ceqReg_poolS_of_poolEq := SSA.RunOrder.SC.Std.ceqReg_pool_of_poolEq
alias poolEqAtS_ax := SSA.Designated.SC.Std.poolEqAt_ax
alias poolEqAt_ax := SSA.Designated.SC.Std.poolEqAtR_ax
alias poolEqAt_law_std := SSA.RunOrder.SC.Std.poolEqAtR_law_std
alias poolRoLawsS_proved := SSA.Designated.SC.Std.poolRoLaws_proved
alias poolRoLaws_proved := SSA.Designated.SC.Std.poolRoLawsR_proved
alias poolThreadLawsS_std := SSA.RunOrder.SC.Std.poolThreadLaws_std
alias poolThreadLaws_std := SSA.Designated.SC.Std.poolThreadLawsR_std
alias prog3_poolS_proved := SSA.Designated.SC.Std.prog3_pool_proved
alias prog3_pool_proved := SSA.Designated.SC.Std.prog3_poolR_proved
export SSA.RunOrder.SC.Std (poolEq sat_poolEq_proved)

end SC.Std

namespace SC.Std.CEq

alias poolEqAtS_std := SSA.RunOrder.SC.Std.CEq.poolEqAt_std
alias poolEqAtS_std_inner := SSA.RunOrder.SC.Std.CEq.poolEqAt_std_inner
alias poolEqAtS_std_of_thr := SSA.RunOrder.SC.Std.CEq.poolEqAt_std_of_thr
alias poolEqAt_std := SSA.RunOrder.SC.Std.CEq.poolEqAtR_std
alias poolEqAt_std_inner := SSA.RunOrder.SC.Std.CEq.poolEqAtR_std_inner
export SSA.RunOrder.SC.Std.CEq (ctxEqR_std ctxEq_std out_ctx_std sound_std)

end SC.Std.CEq

namespace SC.TEqAt

alias poolEqAt := SSA.Designated.SC.TEqAt.poolEqAtR
alias poolEqAtS := SSA.Designated.SC.TEqAt.poolEqAt

end SC.TEqAt

namespace SC.TEqMono

alias poolRel := SSA.Designated.SC.TEqMono.poolRelR
alias poolRelS := SSA.Designated.SC.TEqMono.poolRel

end SC.TEqMono

end SSA.PoolOrders
