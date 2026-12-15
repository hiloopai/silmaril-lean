module

public import Silmaril.SSA.IndexedKrishnaswami.Subst
public import Silmaril.SSA.IndexedKrishnaswami.SubstOps

public section

namespace Silmaril.Proofs.SSA.IndexedKrishnaswami

open _root_.SSA SSA.Indexed

open SSA.EEC (VTy Stoup)

variable {S : Sig} {d : Dialect}

theorem expand_subst_expr {ε : Eff} {Γ : Ctx S} {A : S.Ty} {Ξ : Ctx S} (σ : Subst Γ Ξ) :
    (t : Expr d S ε Γ A) → (t.subst σ).expand = t.expand.subst σ
  | .var x => Expr.expand_quote _ _
  | .pop p t => by
      simp only [Expr.subst, Expr.expand, Tm.subst,
        expand_subst_expr σ t]
  | .eop f t => by
      simp only [Expr.subst, Expr.expand, Tm.subst,
        expand_subst_expr σ t]
  | .let_ t u => by
      simp only [Expr.subst, Expr.expand, Tm.subst,
        expand_subst_expr σ t, expand_subst_expr σ.lift u]
  | .letpair t u => by
      simp only [Expr.subst, Expr.expand, Tm.subst,
        expand_subst_expr σ t, expand_subst_expr σ.lift.lift u]
  | .iter t u => by
      simp only [Expr.subst, Expr.expand, Tm.subst,
        expand_subst_expr σ t, expand_subst_expr σ.lift u]
  | .tuple s A xs => by
      simp only [Expr.subst, Expr.expand, Iter.tuple_subst]
      exact congrArg _ (funext fun i => expand_subst_expr σ (xs i))
  | .get s A i t => by
      simp only [Expr.subst, Expr.expand, Iter.get_subst]
      rw [expand_subst_expr σ t]
  | .tag s A i t => by
      simp only [Expr.subst, Expr.expand, Iter.inj_subst]
      rw [expand_subst_expr σ t]
  | .cases s A v k => by
      simp only [Expr.subst, Expr.expand, Iter.cases_subst]
      rw [expand_subst_expr σ v]
      exact congrArg _ (funext fun i => expand_subst_expr σ.lift (k i))

theorem expand_subst_control {Γ : Ctx S} {L : S.LTy} {P : S.CTy} {Ξ : Ctx S} (σ : Subst Γ Ξ) :
    (t : Control d S Γ L P) → (t.subst σ).expand = t.expand.subst σ
  | .stoup => rfl
  | .lam t => by
      simp only [Control.subst, Control.expand, LTm.subst,
        expand_subst_control σ.lift t]
  | .fix t u => by
      simp only [Control.subst, Control.expand, LTm.subst,
        expand_subst_control σ t, expand_subst_control σ u]
  | .app t v => by
      simp only [Control.subst, Control.expand, LTm.subst,
        expand_subst_control σ t, expand_subst_expr σ v]
  | .let_ v t => by
      simp only [Control.subst, Control.expand, LTm.subst,
        expand_subst_expr σ v, expand_subst_control σ.lift t]
  | .op f v t => by
      simp only [Control.subst, Control.expand, LTm.subst,
        expand_subst_expr σ v, expand_subst_control σ.lift t]
  | .letpair v t => by
      simp only [Control.subst, Control.expand, LTm.subst,
        expand_subst_expr σ v, expand_subst_control σ.lift.lift t]
  | .slet t u => by
      simp only [Control.subst, Control.expand, LTm.subst,
        expand_subst_control σ t, expand_subst_control σ u]
  | .tuple s A xs => by
      simp only [Control.subst, Control.expand, Lab.tuple_subst]
      exact congrArg _ (funext fun i => expand_subst_control σ (xs i))
  | .get s A i t => by
      simp only [Control.subst, Control.expand, Lab.get_subst]
      rw [expand_subst_control σ t]
  | .cases s A v k => by
      simp only [Control.subst, Control.expand, Lab.cases_subst]
      rw [expand_subst_expr σ v]
      exact congrArg _ (funext fun i => expand_subst_control σ.lift (k i))

mutual
theorem expand_subst_value {Γ : SSA.EEC.Ctx S} {A : VTy S.Base}
    {Ξ : SSA.EEC.Ctx S} (σ : SSA.EEC.Subst Γ Ξ) :
    (t : Value d S Γ A) → (t.subst σ).expand = t.expand.subst σ
  | .var x => Value.expand_quote _ _
  | .pop p v => by
      simp only [Value.subst, Value.expand, SSA.EEC.Val.subst,
        expand_subst_value σ v]
  | .llam t => by
      simp only [Value.subst, Value.expand, SSA.EEC.Val.subst,
        expand_subst_comp σ t]
  | .let_ v w => by
      simp only [Value.subst, Value.expand, SSA.EEC.Val.subst,
        expand_subst_value σ v, expand_subst_value σ.lift w]
  | .letpair v w => by
      simp only [Value.subst, Value.expand, SSA.EEC.Val.subst,
        expand_subst_value σ v, expand_subst_value σ.lift.lift w]
  | .tuple s A xs => by
      simp only [Value.subst, Value.expand, EEC.tuple_subst]
      exact congrArg _ (funext fun i => expand_subst_value σ (xs i))
  | .get s A i t => by
      simp only [Value.subst, Value.expand, EEC.get_subst]
      rw [expand_subst_value σ t]
  | .tag s A i t => by
      simp only [Value.subst, Value.expand, EEC.inj_subst]
      rw [expand_subst_value σ t]
  | .cases s A v k => by
      simp only [Value.subst, Value.expand, EEC.vcases_subst]
      rw [expand_subst_value σ v]
      exact congrArg _ (funext fun i => expand_subst_value σ.lift (k i))

theorem expand_subst_comp {Γ : SSA.EEC.Ctx S} {Δ : Stoup S} {P : SSA.EEC.CTy S.Base}
    {Ξ : SSA.EEC.Ctx S} (σ : SSA.EEC.Subst Γ Ξ) :
    (t : Comp d S Γ Δ P) → (t.subst σ).expand = t.expand.subst σ
  | .let_ v t => by
      simp only [Comp.subst, Comp.expand, SSA.EEC.Cmp.subst,
        expand_subst_value σ v, expand_subst_comp σ.lift t]
  | .letpair v t => by
      simp only [Comp.subst, Comp.expand, SSA.EEC.Cmp.subst,
        expand_subst_value σ v, expand_subst_comp σ.lift.lift t]
  | .stoup => rfl
  | .lapp v t => by
      simp only [Comp.subst, Comp.expand, SSA.EEC.Cmp.subst,
        expand_subst_value σ v, expand_subst_comp σ t]
  | .slet t u => by
      simp only [Comp.subst, Comp.expand, SSA.EEC.Cmp.subst,
        expand_subst_comp σ t, expand_subst_comp σ u]
  | .star => rfl
  | .letstar t u => by
      simp only [Comp.subst, Comp.expand, SSA.EEC.Cmp.subst,
        expand_subst_comp σ t, expand_subst_comp σ u]
  | .tens v t => by
      simp only [Comp.subst, Comp.expand, SSA.EEC.Cmp.subst,
        expand_subst_value σ v, expand_subst_comp σ t]
  | .lettens t u => by
      simp only [Comp.subst, Comp.expand, SSA.EEC.Cmp.subst,
        expand_subst_comp σ t, expand_subst_comp σ.lift u]
  | .lam t => by
      simp only [Comp.subst, Comp.expand, SSA.EEC.Cmp.subst,
        expand_subst_comp σ.lift t]
  | .app t v => by
      simp only [Comp.subst, Comp.expand, SSA.EEC.Cmp.subst,
        expand_subst_comp σ t, expand_subst_value σ v]
  | .opd f v => by
      simp only [Comp.subst, Comp.expand, SSA.EEC.Cmp.subst,
        expand_subst_value σ v]
  | .opl f v t => by
      simp only [Comp.subst, Comp.expand, SSA.EEC.Cmp.subst,
        expand_subst_value σ v, expand_subst_comp σ t]
  | .iter t u => by
      simp only [Comp.subst, Comp.expand, SSA.EEC.Cmp.subst,
        expand_subst_comp σ t, expand_subst_comp σ u]
  | .fix t u => by
      simp only [Comp.subst, Comp.expand, SSA.EEC.Cmp.subst,
        expand_subst_comp σ t, expand_subst_comp σ u]
  | .tuple s A xs => by
      simp only [Comp.subst, Comp.expand, EEC.record_subst]
      exact congrArg _ (funext fun i => expand_subst_comp σ (xs i))
  | .get s A i t => by
      simp only [Comp.subst, Comp.expand, EEC.proj_subst]
      rw [expand_subst_comp σ t]
  | .tag s A i t => by
      simp only [Comp.subst, Comp.expand, EEC.inject_subst]
      rw [expand_subst_comp σ t]
  | .cases s A v k => by
      simp only [Comp.subst, Comp.expand, EEC.ccases_subst]
      rw [expand_subst_value σ v]
      exact congrArg _ (funext fun i => expand_subst_comp σ.lift (k i))
  | .matchSum s A v k => by
      simp only [Comp.subst, Comp.expand, EEC.matchSum_subst]
      rw [expand_subst_comp σ v]
      exact congrArg _ (funext fun i => expand_subst_comp σ (k i))

end

end Silmaril.Proofs.SSA.IndexedKrishnaswami
