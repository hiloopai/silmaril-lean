module

public import Silmaril.SSA.IndexedKrishnaswami.Lab
public import Silmaril.SSA.IndexedKrishnaswami.EEC

public section

namespace Silmaril.Proofs.SSA.IndexedKrishnaswami

open _root_.SSA SSA.Indexed
open SSA.EEC (VTy Stoup)

variable {S : Sig}

theorem expand_quote_expr (d : Dialect) {ε : Eff} {Γ : Ctx S} {A : S.Ty} :
    (t : Tm S ε Γ A) → (Expr.quote d t).expand = t
  | .var x => rfl
  | .pop p t => congrArg (Tm.pop p) (expand_quote_expr d t)
  | .eop f t => congrArg (Tm.eop f) (expand_quote_expr d t)
  | .let_ t u => by
      change Tm.let_ (Expr.quote d t).expand (Expr.quote d u).expand = _
      rw [expand_quote_expr d t, expand_quote_expr d u]
  | .unit => rfl
  | .pair t u => by
      change Tm.pair (Expr.quote d t).expand (Expr.quote d u).expand = _
      rw [expand_quote_expr d t, expand_quote_expr d u]
  | .letpair t u => by
      change Tm.letpair (Expr.quote d t).expand (Expr.quote d u).expand = _
      rw [expand_quote_expr d t, expand_quote_expr d u]
  | .inl t => congrArg (Tm.inl) (expand_quote_expr d t)
  | .inr t => congrArg (Tm.inr) (expand_quote_expr d t)
  | .case t u w => by
      change Tm.case (Expr.quote d t).expand (Expr.quote d u).expand (Expr.quote d w).expand = _
      rw [expand_quote_expr d t, expand_quote_expr d u, expand_quote_expr d w]
  | .abort t => congrArg (Tm.abort) (expand_quote_expr d t)
  | .iter t u => by
      change Tm.iter (Expr.quote d t).expand (Expr.quote d u).expand = _
      rw [expand_quote_expr d t, expand_quote_expr d u]

theorem expand_quote_control (d : Dialect) {Γ : Ctx S} {L : S.LTy} {P : S.CTy} :
    (t : LTm S Γ L P) → (Control.quote d t).expand = t
  | .stoup => rfl
  | .fst t => congrArg (LTm.fst) (expand_quote_control d t)
  | .snd t => congrArg (LTm.snd) (expand_quote_control d t)
  | .pair t u => by
      change LTm.pair (Control.quote d t).expand (Control.quote d u).expand = _
      rw [expand_quote_control d t, expand_quote_control d u]
  | .top => rfl
  | .lam t => congrArg (LTm.lam) (expand_quote_control d t)
  | .fix t u => by
      change LTm.fix (Control.quote d t).expand (Control.quote d u).expand = _
      rw [expand_quote_control d t, expand_quote_control d u]
  | .app t v => by
      change LTm.app (Control.quote d t).expand (Expr.quote d v).expand = _
      rw [expand_quote_control d t, expand_quote_expr d v]
  | .let_ v t => by
      change LTm.let_ (Expr.quote d v).expand (Control.quote d t).expand = _
      rw [expand_quote_expr d v, expand_quote_control d t]
  | .op f v t => by
      change LTm.op f (Expr.quote d v).expand (Control.quote d t).expand = _
      rw [expand_quote_expr d v, expand_quote_control d t]
  | .letpair v t => by
      change LTm.letpair (Expr.quote d v).expand (Control.quote d t).expand = _
      rw [expand_quote_expr d v, expand_quote_control d t]
  | .case v t u => by
      change LTm.case (Expr.quote d v).expand (Control.quote d t).expand (Control.quote d u).expand = _
      rw [expand_quote_expr d v, expand_quote_control d t, expand_quote_control d u]
  | .abort v => congrArg (LTm.abort) (expand_quote_expr d v)
  | .slet t u => by
      change LTm.slet (Control.quote d t).expand (Control.quote d u).expand = _
      rw [expand_quote_control d t, expand_quote_control d u]

mutual
theorem expand_quote_value (d : Dialect) {Γ : SSA.EEC.Ctx S} {A : VTy S.Base} :
    (t : SSA.EEC.Val S Γ A) → (Value.quote d t).expand = t
  | .var x => rfl
  | .unit => rfl
  | .pair v w => by
      change SSA.EEC.Val.pair (Value.quote d v).expand (Value.quote d w).expand = _
      rw [expand_quote_value d v, expand_quote_value d w]
  | .pop p v => congrArg (SSA.EEC.Val.pop p) (expand_quote_value d v)
  | .inl v => congrArg (SSA.EEC.Val.inl) (expand_quote_value d v)
  | .inr v => congrArg (SSA.EEC.Val.inr) (expand_quote_value d v)
  | .llam t => congrArg (SSA.EEC.Val.llam) (expand_quote_comp d t)
  | .let_ v w => by
      change SSA.EEC.Val.let_ (Value.quote d v).expand (Value.quote d w).expand = _
      rw [expand_quote_value d v, expand_quote_value d w]
  | .letpair v w => by
      change SSA.EEC.Val.letpair (Value.quote d v).expand (Value.quote d w).expand = _
      rw [expand_quote_value d v, expand_quote_value d w]
  | .case v w y => by
      change SSA.EEC.Val.case (Value.quote d v).expand (Value.quote d w).expand (Value.quote d y).expand = _
      rw [expand_quote_value d v, expand_quote_value d w, expand_quote_value d y]
  | .abort v => congrArg (SSA.EEC.Val.abort) (expand_quote_value d v)

theorem expand_quote_comp (d : Dialect) {Γ : SSA.EEC.Ctx S} {Δ : Stoup S} {P : SSA.EEC.CTy S.Base} :
    (t : SSA.EEC.Cmp S Γ Δ P) → (Comp.quote d t).expand = t
  | .let_ v t => by
      change SSA.EEC.Cmp.let_ (Value.quote d v).expand (Comp.quote d t).expand = _
      rw [expand_quote_value d v, expand_quote_comp d t]
  | .letpair v t => by
      change SSA.EEC.Cmp.letpair (Value.quote d v).expand (Comp.quote d t).expand = _
      rw [expand_quote_value d v, expand_quote_comp d t]
  | .case v t u => by
      change SSA.EEC.Cmp.case (Value.quote d v).expand (Comp.quote d t).expand (Comp.quote d u).expand = _
      rw [expand_quote_value d v, expand_quote_comp d t, expand_quote_comp d u]
  | .abort v => congrArg (SSA.EEC.Cmp.abort) (expand_quote_value d v)
  | .stoup => rfl
  | .lapp v t => by
      change SSA.EEC.Cmp.lapp (Value.quote d v).expand (Comp.quote d t).expand = _
      rw [expand_quote_value d v, expand_quote_comp d t]
  | .slet t u => by
      change SSA.EEC.Cmp.slet (Comp.quote d t).expand (Comp.quote d u).expand = _
      rw [expand_quote_comp d t, expand_quote_comp d u]
  | .star => rfl
  | .letstar t u => by
      change SSA.EEC.Cmp.letstar (Comp.quote d t).expand (Comp.quote d u).expand = _
      rw [expand_quote_comp d t, expand_quote_comp d u]
  | .tens v t => by
      change SSA.EEC.Cmp.tens (Value.quote d v).expand (Comp.quote d t).expand = _
      rw [expand_quote_value d v, expand_quote_comp d t]
  | .lettens t u => by
      change SSA.EEC.Cmp.lettens (Comp.quote d t).expand (Comp.quote d u).expand = _
      rw [expand_quote_comp d t, expand_quote_comp d u]
  | .lam t => congrArg (SSA.EEC.Cmp.lam) (expand_quote_comp d t)
  | .app t v => by
      change SSA.EEC.Cmp.app (Comp.quote d t).expand (Value.quote d v).expand = _
      rw [expand_quote_comp d t, expand_quote_value d v]
  | .pair t u => by
      change SSA.EEC.Cmp.pair (Comp.quote d t).expand (Comp.quote d u).expand = _
      rw [expand_quote_comp d t, expand_quote_comp d u]
  | .fst t => congrArg (SSA.EEC.Cmp.fst) (expand_quote_comp d t)
  | .snd t => congrArg (SSA.EEC.Cmp.snd) (expand_quote_comp d t)
  | .top => rfl
  | .inl t => congrArg (SSA.EEC.Cmp.inl) (expand_quote_comp d t)
  | .inr t => congrArg (SSA.EEC.Cmp.inr) (expand_quote_comp d t)
  | .match_ t u z => by
      change SSA.EEC.Cmp.match_ (Comp.quote d t).expand (Comp.quote d u).expand (Comp.quote d z).expand = _
      rw [expand_quote_comp d t, expand_quote_comp d u, expand_quote_comp d z]
  | .absurd t => congrArg (SSA.EEC.Cmp.absurd) (expand_quote_comp d t)
  | .opd f v => congrArg (SSA.EEC.Cmp.opd f) (expand_quote_value d v)
  | .opl f v t => by
      change SSA.EEC.Cmp.opl f (Value.quote d v).expand (Comp.quote d t).expand = _
      rw [expand_quote_value d v, expand_quote_comp d t]
  | .iter t u => by
      change SSA.EEC.Cmp.iter (Comp.quote d t).expand (Comp.quote d u).expand = _
      rw [expand_quote_comp d t, expand_quote_comp d u]
  | .fix t u => by
      change SSA.EEC.Cmp.fix (Comp.quote d t).expand (Comp.quote d u).expand = _
      rw [expand_quote_comp d t, expand_quote_comp d u]

end

end Silmaril.Proofs.SSA.IndexedKrishnaswami
