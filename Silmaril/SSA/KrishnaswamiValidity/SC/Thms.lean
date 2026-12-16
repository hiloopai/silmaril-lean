module

public import Silmaril.SSA.KrishnaswamiBridge.SC.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Compatibility.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Conc.EraseEq.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Conc.EraseSound.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Conc.MetaStd.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Std.Example.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Std.LeTEq.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Std.MetaComm.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Std.MetaRewrite.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Std.UnitDeadlock.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Thread.PoolValidSafe.Thms

/-!
# Neel Krishnaswami’s SC SSA layer

Public import for `lean/SSA/SC.lean` in *ssa-v2* at
`6e048a653d77c3682827cb4f9676d39c2986063a`. See `docs/ssa/ssa-v2/krishnaswami-validity.md`.
-/

-- Keep the earlier SC names and expose the algebra with separate action laws.

namespace SSA.SC.Graded

export _root_.SSA.Ref.Graded (CtxEqAt)

end SSA.SC.Graded

namespace SSA.SC.Graded.CtxEqAt

export _root_.SSA.Ref.Graded.CtxEqAt (of_er_eeqv of_er_eq out_er symm trans)

end SSA.SC.Graded.CtxEqAt

namespace SSA.SC.Std.Graded

export _root_.SSA.Std.Graded (arrBeta_left arr_beta arr_eta arr_eta_inv cder_spawn child1_der
  child2_der choiceRules choiceRules_all dlChild_der dlProg_der dlProg_valid exitL_der
  exitL_le_teq exitR_der lockLR_valid lockL_valid n1L_der n1L_valid n1R_der n1R_valid n1_eff n3
  prod_eta prod_eta_conv prog1_der prog1_run prog1_total prog2_der prog2_run prog2_total
  rest2W_der rewrite_typing rewrite_typing_at sum_eta sum_eta_conv unit_forkJoin_of_der)

end SSA.SC.Std.Graded

namespace SSA.SC.Std.Graded.CDerOn

export _root_.SSA.Std.Graded.CDerOn (out_det_std out_nb_std out_ro_one_std out_ro_std
  unit_nb_of_ro_std unit_std)

end SSA.SC.Std.Graded.CDerOn

namespace SSA.SC.Std.Graded.CEq

export _root_.SSA.Std.Graded.CEq (unit_iff_std)

end SSA.SC.Std.Graded.CEq

namespace SSA.SC.Std.Graded.CLe

export _root_.SSA.Std.Graded.CLe (poolLeAt_std poolLeAt_std_inner)

end SSA.SC.Std.Graded.CLe
