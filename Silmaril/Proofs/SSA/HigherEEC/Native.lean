module

public import Silmaril.SSA.HigherEEC.Defs
public import Silmaril.SSA.Krishnaswami.EEC.Eqv.Thms
public import Silmaril.SSA.Krishnaswami.EEC.SubstLemmas.Thms

public section

namespace Silmaril.Proofs.SSA.HigherEEC.Native

open _root_.SSA (Sig)
open _root_.SSA.EEC Silmaril.SSA.HigherEEC.Native

variable {S : Sig} {Γ : Ctx S} {Δ : Stoup S} {A : VTy S.Base} {P Q : CTy S.Base}
  {U : Side S}

theorem call_close (t : Cmp S (A :: Γ) (some P) Q) (v : Val S Γ A) (k : Cmp S Γ Δ P) :
    CEq U (call (close t) v k) ((t.subst₁ v).ssubst k) := by
  apply CEq.trans (CEq.app_congr (CEq.lolli_beta _ _) (VEq.refl v))
  simp only [Cmp.ssubst]
  simpa only [Cmp.ssubst_subst₁, Cmp.wk_subst₁] using
    (CEq.arr_beta (U := U) (t.ssubst k.wk) v)

theorem close_call (k : Val S Γ (Fun A P Q)) :
    VEq U (close (call k.wk (.var .z) .stoup)) k :=
  (VEq.llam_congr (CEq.arr_eta (.lapp k .stoup))).trans (VEq.lolli_eta k)

theorem beta (b : Val S (A :: Γ) (.lolli P Q)) (v : Val S Γ A) :
    VEq U (app (lam b) v) (b.subst₁ v) := by
  apply VEq.trans (VEq.llam_congr (call_close (.lapp b .stoup) v .stoup))
  rw [Cmp.ssubst_stoup]; exact VEq.lolli_eta (b.subst₁ v)

theorem eta (k : Val S Γ (Fun A P Q)) : VEq U (lam (app k.wk (.var .z))) k := by
  apply VEq.trans _ (close_call k)
  apply VEq.llam_congr
  apply CEq.lam_congr
  simpa only [app, Cmp.ssubst_stoup] using
    (CEq.lolli_beta (U := U) (call k.wk (.var .z) .stoup) .stoup)

theorem call_labelOp (f : S.EOp) (v : Val S Γ (ofTy (S.esrc f)))
    (k : Cmp S Γ Δ (.arr (ofTy (S.etrg f)) .ans)) :
    CEq U (call (labelOp f) v k) (.opl f v k) := by
  simpa [labelOp, Cmp.subst₁, Cmp.subst, Val.subst, Cmp.ssubst, Subst.cons] using
    call_close (U := U) (.opl f (.var .z) .stoup) v k

theorem call_directOp (f : S.EOp) (v : Val S Γ (ofTy (S.esrc f))) :
    CEq U (call (directOp f) v .star) (.opd f v) := by
  apply CEq.trans _ (CEq.one_beta _)
  simpa [directOp, Cmp.subst₁, Cmp.subst, Val.subst, Cmp.ssubst, Subst.cons] using
    call_close (U := U) (.letstar .stoup (.opd f (.var .z))) v .star

end Silmaril.Proofs.SSA.HigherEEC.Native
