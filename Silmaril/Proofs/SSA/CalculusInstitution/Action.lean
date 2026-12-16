module

public import Silmaril.SSA.CalculusInstitution.Inline

public section

namespace Silmaril.Proofs.SSA.CalculusInstitution.Action

open _root_.SSA Silmaril.SSA.CalculusInstitution Silmaril.SSA.CalculusInstitution.SigMap

variable {S T U : Sig} (f : SigMap S T) (g : SigMap T U)

@[simp] theorem ty_id (a : S.Ty) : (identity S).ty a = a := substTy_id a

theorem ty_comp (a : S.Ty) : (f.comp g).ty a = g.ty (f.ty a) := substTy_comp _ _ a

@[simp] theorem ctx_id (Γ : Ctx S) : (identity S).ctx Γ = Γ := by
  induction Γ <;> simp [ctx, *]

theorem ctx_comp (Γ : Ctx S) : (f.comp g).ctx Γ = g.ctx (f.ctx Γ) := by
  induction Γ <;> simp [ctx, ty_comp, *]

theorem var_id {Γ : Ctx S} {A : S.Ty} (x : Var Γ A) :
    HEq ((identity S).var x) x := by
  induction x <;> simp only [var] <;> congr 1 <;> simp_all

theorem var_comp {Γ : Ctx S} {A : S.Ty} (x : Var Γ A) :
    HEq ((f.comp g).var x) (g.var (f.var x)) := by
  induction x <;> simp only [var] <;> congr 1 <;> simp_all [ctx_comp, ty_comp]

private theorem popAt_congr {ε : Eff} {p : T.POp} {Γ Δ : Ctx T} {A A' B B' : T.Ty}
    {s : A = T.psrc p} {t : B = T.ptrg p} {s' : A' = T.psrc p} {t' : B' = T.ptrg p}
    {a : Tm T ε Γ A} {a' : Tm T ε Δ A'} (hΓ : Γ = Δ) (h : HEq a a') :
    HEq (popAt p s t a) (popAt p s' t' a') := by
  subst Γ A B A' B'; rw [eq_of_heq h]

private theorem tm_popAt {ε : Eff} {Γ : Ctx S} {A B : S.Ty}
    (p : S.POp) (s : A = S.psrc p) (t : B = S.ptrg p) (a : Tm S ε Γ A) :
    f.tm (popAt p s t a) =
      popAt (f.pop p) ((congrArg f.ty s).trans (f.psrc p))
        ((congrArg f.ty t).trans (f.ptrg p)) (f.tm a) := by
  subst A B; rfl

private theorem eopAt_congr {p : T.EOp} {Γ Δ : Ctx T} {A A' B B' : T.Ty}
    {s : A = T.esrc p} {t : B = T.etrg p} {s' : A' = T.esrc p} {t' : B' = T.etrg p}
    {a : Tm T .imp Γ A} {a' : Tm T .imp Δ A'} (hΓ : Γ = Δ) (h : HEq a a') :
    HEq (eopAt p s t a) (eopAt p s' t' a') := by
  subst Γ A B A' B'; rw [eq_of_heq h]

private theorem tm_eopAt {Γ : Ctx S} {A B : S.Ty}
    (p : S.EOp) (s : A = S.esrc p) (t : B = S.etrg p) (a : Tm S .imp Γ A) :
    f.tm (eopAt p s t a) =
      eopAt (f.eop p) ((congrArg f.ty s).trans (f.esrc p))
        ((congrArg f.ty t).trans (f.etrg p)) (f.tm a) := by
  subst A B; rfl

theorem tm_id {ε : Eff} {Γ : Ctx S} {A : S.Ty} (a : Tm S ε Γ A) :
    HEq ((identity S).tm a) a := by
  induction a <;> simp only [tm]
  case pop p a ih => exact popAt_congr (s' := rfl) (t' := rfl) (ctx_id _) ih
  case eop e a ih => exact eopAt_congr (s' := rfl) (t' := rfl) (ctx_id _) ih
  all_goals congr 1 <;> simp_all [var_id]

theorem tm_comp {ε : Eff} {Γ : Ctx S} {A : S.Ty} (a : Tm S ε Γ A) :
    HEq ((f.comp g).tm a) (g.tm (f.tm a)) := by
  induction a <;> simp only [tm, tm_popAt, tm_eopAt]
  case pop p a ih => exact popAt_congr (ctx_comp _ _ _) ih
  case eop e a ih => exact eopAt_congr (ctx_comp _ _ _) ih
  all_goals congr 1 <;> simp_all [var_comp, ctx_comp, ty_comp]

@[simp] theorem lty_id (l : S.LTy) : (identity S).lty l = l := by
  induction l <;> simp [lty, *]

theorem lty_comp (l : S.LTy) : (f.comp g).lty l = g.lty (f.lty l) := by
  induction l <;> simp [lty, ty_comp, *]

@[simp] theorem cty_id (p : S.CTy) : (identity S).cty p = p := by
  cases p <;> simp [cty]

theorem cty_comp (p : S.CTy) : (f.comp g).cty p = g.cty (f.cty p) := by
  cases p <;> simp [cty, lty_comp]

private theorem opAt_congr {e : T.EOp} {Γ Δ : Ctx T} {L L' : T.LTy} {A A' B B' : T.Ty}
    {s : A = T.esrc e} {t : B = T.etrg e} {s' : A' = T.esrc e} {t' : B' = T.etrg e}
    {a : Tm T .pure Γ A} {a' : Tm T .pure Δ A'}
    {b : Reg T (B :: Γ) L} {b' : Reg T (B' :: Δ) L'}
    (hΓ : Γ = Δ) (hL : L = L') (h : HEq a a') (k : HEq b b') :
    HEq (opAt e s t a b) (opAt e s' t' a' b') := by
  subst Γ L A B A' B'; rw [eq_of_heq h, eq_of_heq k]

private theorem ltm_opAt {Γ : Ctx S} {L : S.LTy} {A B : S.Ty} (e : S.EOp)
    (s : A = S.esrc e) (t : B = S.etrg e) (a : Tm S .pure Γ A) (b : Reg S (B :: Γ) L) :
    f.ltm (opAt e s t a b) =
      opAt (f.eop e) ((congrArg f.ty s).trans (f.esrc e))
        ((congrArg f.ty t).trans (f.etrg e)) (f.tm a) (f.ltm b) := by
  subst A B; rfl

theorem ltm_id {Γ : Ctx S} {L : S.LTy} {P : S.CTy} (t : LTm S Γ L P) :
    HEq ((identity S).ltm t) t := by
  induction t <;> simp only [ltm]
  case op e a r ih => exact opAt_congr (s' := rfl) (t' := rfl) (ctx_id _) (lty_id _) (tm_id a) ih
  all_goals congr 1 <;> first | exact tm_id _ | simp_all

theorem ltm_comp {Γ : Ctx S} {L : S.LTy} {P : S.CTy} (t : LTm S Γ L P) :
    HEq ((f.comp g).ltm t) (g.ltm (f.ltm t)) := by
  induction t <;> simp only [ltm, ltm_opAt]
  case op e a r ih => exact opAt_congr (ctx_comp _ _ _) (lty_comp _ _ _) (tm_comp f g a) ih
  all_goals congr 1 <;> first | exact tm_comp f g _ | simp_all [ctx_comp, ty_comp, lty_comp, cty_comp]

theorem equation_id {ε : Eff} (e : Equation (direct ε) S) : (identity S).equation e = e := by
  rcases e with ⟨⟨Γ, A⟩, a, b⟩
  unfold equation
  congr 1 <;> simp_all [tm_id]

theorem equation_comp {ε : Eff} (e : Equation (direct ε) S) :
    (f.comp g).equation e = g.equation (f.equation e) := by
  rcases e with ⟨⟨Γ, A⟩, a, b⟩
  unfold equation
  congr 1 <;> simp_all [ctx_comp, ty_comp, tm_comp]

theorem labelEquation_id (e : Equation labels S) : (identity S).labelEquation e = e := by
  rcases e with ⟨⟨Γ, L, P⟩, a, b⟩
  unfold labelEquation
  congr 1 <;> simp_all [ltm_id]

theorem labelEquation_comp (e : Equation labels S) :
    (f.comp g).labelEquation e = g.labelEquation (f.labelEquation e) := by
  rcases e with ⟨⟨Γ, L, P⟩, a, b⟩
  unfold labelEquation
  congr 1 <;> simp_all [ctx_comp, lty_comp, cty_comp, ltm_comp]

end Silmaril.Proofs.SSA.CalculusInstitution.Action
