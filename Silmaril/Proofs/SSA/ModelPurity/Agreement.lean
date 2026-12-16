module

public import Silmaril.SSA.ModelPurity.Defs

public section

namespace Silmaril.SSA.ModelPurity.Proofs

open _root_.SSA EEC CategoryTheory MonoidalCategory CartesianMonoidalCategory

universe v u

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]
    {S : Sig} {M : ElgotModel V} (I : EEC.Interp S M)

theorem ctx_eq (Γ : EEC.Ctx S) : (restrict I).ctx Γ = I.ctx Γ := by
  induction Γ with
  | nil => rfl
  | cons _ _ ih => simp only [PureInterp.ctx, EEC.Interp.ctx, ih]

private theorem var_eq {Γ : EEC.Ctx S} {A} (x : EEC.Var Γ A) :
    HEq ((restrict I).var x) (I.var x) := by
  induction x <;> simp only [PureInterp.var, EEC.Interp.var] <;> congr <;> apply ctx_eq

private def AgreeV (Γ : EEC.Ctx S) (A : VTy S.Base) (t : Val S Γ A) :=
  ∀ h, HEq ((restrict I).val t h) (I.interpV t)

private def AgreeC (Γ : EEC.Ctx S) (Δ : Stoup S) (P : CTy S.Base) (t : Cmp S Γ Δ P) :=
  ∀ h, HEq ((restrict I).cmp t h) (I.interpC t)

private theorem agree :
    (∀ Γ A t, AgreeV I Γ A t) ∧ (∀ Γ Δ P t, AgreeC I Γ Δ P t) := by
  constructor
  case' left =>
    intro Γ A t
    apply Val.rec (motive_1 := AgreeV I) (motive_2 := AgreeC I) (t := t)
  case' right =>
    intro Γ Δ P t
    apply Cmp.rec (motive_1 := AgreeV I) (motive_2 := AgreeC I) (t := t)
  all_goals
    intros
    simp only [AgreeC, AgreeV] at *
    intro h
    first
    | exact Bool.noConfusion h
    | simp only [PureInterp.cmp, PureInterp.val, EEC.Interp.interpC, EEC.Interp.interpV]
      repeat' first | exact ctx_eq .. | exact var_eq .. | apply_assumption | congr 1

theorem val_agrees {Γ : EEC.Ctx S} {A} (t : Val S Γ A) (h : t.isPure = true) :
    HEq ((restrict I).val t h) (I.interpV t) := (agree I).1 Γ A t h

theorem cmp_agrees {Γ : EEC.Ctx S} {Δ P} (t : Cmp S Γ Δ P) (h : t.isPure = true) :
    HEq ((restrict I).cmp t h) (I.interpC t) := (agree I).2 Γ Δ P t h

end Silmaril.SSA.ModelPurity.Proofs
