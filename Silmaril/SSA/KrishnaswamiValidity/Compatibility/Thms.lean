module

public import Silmaril.SSA.KrishnaswamiValidity.Std.EqPoolThr.Thms

/-! SC names shared with the release-acquire layer of Neel Krishnaswami’s *ssa-v2*
at `6e048a653d77c3682827cb4f9676d39c2986063a`. See `docs/ssa/ssa-v2/krishnaswami-validity.md`. -/

-- Keep the earlier SC names and expose the algebra with separate action laws.

namespace SSA.SC.EqSem

export _root_.SSA.Ref.EqSemD16 (SatGraded ofSafe_satGraded)

end SSA.SC.EqSem

namespace SSA.SC.EqSem.SatGraded

export _root_.SSA.Ref.EqSemD16.SatGraded (mono)

end SSA.SC.EqSem.SatGraded

namespace SSA.SC.Graded

export _root_.SSA.Ref.Graded (EffGens)

end SSA.SC.Graded

namespace SSA.SC.Graded.EffGens

export _root_.SSA.Ref.Graded.EffGens (act mk observe rec std)

end SSA.SC.Graded.EffGens

namespace SSA.SC.Std.Graded

export _root_.SSA.Std.Graded (cDer_iff_noFrame cDer_subst cDer_wk eff eff_actValid eff_fx
  exit7_der freeExit_der poolRoLaws_proved poolThreadLaws_std prog3'_der prog3_eq readFree_der
  sat_poolEq_inner_proved sat_poolEq_of_thr sat_poolEq_proved sat_teqEq_inner ssubst_eqLab
  ssubst_eqReg ssubst_lab ssubst_reg teqAt_plug_std)

end SSA.SC.Std.Graded

namespace SSA.SC.Std.Graded.CEq

export _root_.SSA.Std.Graded.CEq (cong_std ctxEq_std ctxEq_std_inner ctxEq_std_of_thr
  exits_closed_ctx_std_inner exits_ctx_std_inner out_closed_ctx_std_inner out_ctx_std
  out_ctx_std_inner out_ctx_std_of_thr poolEqAt_std poolEqAt_std_inner poolEqAt_std_of_thr
  sound_std sound_std_inner sound_std_of_thr sound_std_teq teqAt_ctx_std_inner teqAt_std_inner)

end SSA.SC.Std.Graded.CEq
