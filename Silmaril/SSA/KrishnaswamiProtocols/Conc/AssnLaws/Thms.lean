module

public import Silmaril.SSA.Krishnaswami9BA.Std.Assn.Thms
meta import Lean.Elab.Command

/-!
# Neel Krishnaswami’s assertion laws in the model namespace

`ssa-v2` at `1e57f9a6d08ccf249e943f48566cb0243248574f` moves
`lean/SSA/Std/Assn.lean` to `lean/SSA/Conc/AssnLaws.lean`.
The laws hold for arbitrary models. Silmaril exports their existing
kernel constants under `SSA.Marked.Ref`, preserving both names and
avoiding a second registration of the two typeclass instances.
See `docs/ssa/ssa-v2/krishnaswami-protocols.md`.
-/

open Lean in
run_cmd do
  let laws : Array (Name × Name) := #[
    (`CDer.forkObs, ``SSA.Std.CDer9BA.forkObs),
    (`CDer.joinObs, ``SSA.Std.CDer9BA.joinObs),
    (`CDerOn.exit, ``SSA.Std.CDerOn9BA.exit),
    (`CDerOn.forkObs, ``SSA.Std.CDerOn9BA.forkObs),
    (`CDerOn.joinObs, ``SSA.Std.CDerOn9BA.joinObs),
    (`Entails.trans', ``SSA.Std.Entails.trans'D16),
    (`and_entails_left, ``SSA.Std.and_entails_leftD16),
    (`and_entails_right, ``SSA.Std.and_entails_rightD16),
    (`assn_wk, ``SSA.Std.assn_wkD16),
    (`cellA_split, ``SSA.Std.cellA_splitD16),
    (`cellA_wk, ``SSA.Std.cellA_wkD16),
    (`emp_star, ``SSA.Std.emp_starD16),
    (`entails_frame, ``SSA.Std.entails_frameD16),
    (`entails_of_eq, ``SSA.Std.entails_of_eqD16),
    (`entails_refl, ``SSA.Std.entails_reflD16),
    (`ex_star, ``SSA.Std.ex_starD16),
    (`half_le_one, ``SSA.Std.half_le_one),
    (`half_pos', ``SSA.Std.half_pos'),
    (`handle_wk, ``SSA.Std.handle_wkD16),
    (`instAssociativeAssnStar, ``SSA.Std.instAssociativeAssnD16Star),
    (`instCommutativeAssnStar, ``SSA.Std.instCommutativeAssnD16Star),
    (`join_cell, ``SSA.Std.join_cellD16),
    (`liftA_emp, ``SSA.Std.liftA_empD16),
    (`liftA_ex, ``SSA.Std.liftA_exD16),
    (`liftA_mono, ``SSA.Std.liftA_monoD16),
    (`liftA_star, ``SSA.Std.liftA_starD16),
    (`liftA_wk, ``SSA.Std.liftA_wkD16),
    (`lockA_half, ``SSA.Std.lockA_halfD16),
    (`obsA_erase_insert, ``SSA.Std.obsA_erase_insertD16),
    (`obsA_wk, ``SSA.Std.obsA_wkD16),
    (`star_acq, ``SSA.Std.star_acqD16),
    (`star_assoc, ``SSA.Std.star_assocD16),
    (`star_comm, ``SSA.Std.star_commD16),
    (`star_emp, ``SSA.Std.star_empD16),
    (`star_ex, ``SSA.Std.star_exD16),
    (`star_left_comm, ``SSA.Std.star_left_commD16),
    (`star_mono, ``SSA.Std.star_monoD16),
    (`star_right_comm, ``SSA.Std.star_right_commD16),
    (`star_rotate, ``SSA.Std.star_rotateD16),
    (`subst_sat, ``SSA.Std.subst_satD16),
    (`wk_emp, ``SSA.Std.wk_empD16),
    (`wk_star, ``SSA.Std.wk_starD16)]
  let mut env ← getEnv
  for (suffix, target) in laws do
    let name := `SSA.Marked.Ref ++ suffix
    if env.contains name || (getAliases env name false).any (· != target) then
      throwError "Conflicting export {name} for {target}"
    env := addAlias (env.registerNamespace name.getPrefix) name target
  setEnv env
