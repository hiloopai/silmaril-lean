module

public import Silmaril.SSA.CalculusInstitution.Inline
import Silmaril.Proofs.SSA.CalculusInstitution.Action

/-! # Signature substitution laws on the native syntax, before taking any quotient -/

@[expose] public section

namespace Silmaril.SSA.CalculusInstitution.SigMap

open _root_.SSA

variable {S T U : Sig} (f : SigMap S T) (g : SigMap T U)

@[simp] theorem ty_id (a : S.Ty) : (identity S).ty a = a :=
  Silmaril.Proofs.SSA.CalculusInstitution.Action.ty_id a

theorem ty_comp (a : S.Ty) : (f.comp g).ty a = g.ty (f.ty a) :=
  Silmaril.Proofs.SSA.CalculusInstitution.Action.ty_comp f g a

@[simp] theorem ctx_id (Γ : Ctx S) : (identity S).ctx Γ = Γ :=
  Silmaril.Proofs.SSA.CalculusInstitution.Action.ctx_id Γ

theorem ctx_comp (Γ : Ctx S) : (f.comp g).ctx Γ = g.ctx (f.ctx Γ) :=
  Silmaril.Proofs.SSA.CalculusInstitution.Action.ctx_comp f g Γ

theorem var_id {Γ : Ctx S} {A : S.Ty} (x : Var Γ A) :
    HEq ((identity S).var x) x :=
  Silmaril.Proofs.SSA.CalculusInstitution.Action.var_id x

theorem var_comp {Γ : Ctx S} {A : S.Ty} (x : Var Γ A) :
    HEq ((f.comp g).var x) (g.var (f.var x)) :=
  Silmaril.Proofs.SSA.CalculusInstitution.Action.var_comp f g x

theorem tm_id {ε : Eff} {Γ : Ctx S} {A : S.Ty} (a : Tm S ε Γ A) :
    HEq ((identity S).tm a) a :=
  Silmaril.Proofs.SSA.CalculusInstitution.Action.tm_id a

theorem tm_comp {ε : Eff} {Γ : Ctx S} {A : S.Ty} (a : Tm S ε Γ A) :
    HEq ((f.comp g).tm a) (g.tm (f.tm a)) :=
  Silmaril.Proofs.SSA.CalculusInstitution.Action.tm_comp f g a

@[simp] theorem lty_id (l : S.LTy) : (identity S).lty l = l :=
  Silmaril.Proofs.SSA.CalculusInstitution.Action.lty_id l

theorem lty_comp (l : S.LTy) : (f.comp g).lty l = g.lty (f.lty l) :=
  Silmaril.Proofs.SSA.CalculusInstitution.Action.lty_comp f g l

@[simp] theorem cty_id (p : S.CTy) : (identity S).cty p = p :=
  Silmaril.Proofs.SSA.CalculusInstitution.Action.cty_id p

theorem cty_comp (p : S.CTy) : (f.comp g).cty p = g.cty (f.cty p) :=
  Silmaril.Proofs.SSA.CalculusInstitution.Action.cty_comp f g p

theorem ltm_id {Γ : Ctx S} {L : S.LTy} {P : S.CTy} (t : LTm S Γ L P) :
    HEq ((identity S).ltm t) t :=
  Silmaril.Proofs.SSA.CalculusInstitution.Action.ltm_id t

theorem ltm_comp {Γ : Ctx S} {L : S.LTy} {P : S.CTy} (t : LTm S Γ L P) :
    HEq ((f.comp g).ltm t) (g.ltm (f.ltm t)) :=
  Silmaril.Proofs.SSA.CalculusInstitution.Action.ltm_comp f g t

theorem equation_id {ε : Eff} (e : Equation (direct ε) S) : (identity S).equation e = e :=
  Silmaril.Proofs.SSA.CalculusInstitution.Action.equation_id e

theorem equation_comp {ε : Eff} (e : Equation (direct ε) S) :
    (f.comp g).equation e = g.equation (f.equation e) :=
  Silmaril.Proofs.SSA.CalculusInstitution.Action.equation_comp f g e

theorem labelEquation_id (e : Equation labels S) : (identity S).labelEquation e = e :=
  Silmaril.Proofs.SSA.CalculusInstitution.Action.labelEquation_id e

theorem labelEquation_comp (e : Equation labels S) :
    (f.comp g).labelEquation e = g.labelEquation (f.labelEquation e) :=
  Silmaril.Proofs.SSA.CalculusInstitution.Action.labelEquation_comp f g e

end Silmaril.SSA.CalculusInstitution.SigMap
