module

public import Silmaril.SSA.HigherEEC.Defs
public import Silmaril.SSA.Krishnaswami.EEC.Eqv.Thms
import Silmaril.Proofs.SSA.HigherEEC.Native

/-! # Derived procedure equations for every native uniformity side condition -/

@[expose] public section

namespace Silmaril.SSA.HigherEEC.Native

open _root_.SSA (Sig)
open _root_.SSA.EEC

variable {S : Sig} {Γ : Ctx S} {Δ : Stoup S} {A : VTy S.Base} {P Q : CTy S.Base}
  {U : Side S}

theorem call_close (t : Cmp S (A :: Γ) (some P) Q) (v : Val S Γ A) (k : Cmp S Γ Δ P) :
    CEq U (call (close t) v k) ((t.subst₁ v).ssubst k) :=
  Silmaril.Proofs.SSA.HigherEEC.Native.call_close t v k

theorem close_call (k : Val S Γ (Fun A P Q)) :
    VEq U (close (call k.wk (.var .z) .stoup)) k :=
  Silmaril.Proofs.SSA.HigherEEC.Native.close_call k

theorem beta (b : Val S (A :: Γ) (.lolli P Q)) (v : Val S Γ A) :
    VEq U (app (lam b) v) (b.subst₁ v) :=
  Silmaril.Proofs.SSA.HigherEEC.Native.beta b v

theorem eta (k : Val S Γ (Fun A P Q)) : VEq U (lam (app k.wk (.var .z))) k :=
  Silmaril.Proofs.SSA.HigherEEC.Native.eta k

theorem call_labelOp (f : S.EOp) (v : Val S Γ (ofTy (S.esrc f)))
    (k : Cmp S Γ Δ (.arr (ofTy (S.etrg f)) .ans)) :
    CEq U (call (labelOp f) v k) (.opl f v k) :=
  Silmaril.Proofs.SSA.HigherEEC.Native.call_labelOp f v k

theorem call_directOp (f : S.EOp) (v : Val S Γ (ofTy (S.esrc f))) :
    CEq U (call (directOp f) v .star) (.opd f v) :=
  Silmaril.Proofs.SSA.HigherEEC.Native.call_directOp f v

end Silmaril.SSA.HigherEEC.Native
