module

public import Silmaril.SSA.BasePreservation.RootBeta.Defs

/-! An unrestricted lambda typing admits application to a pure value.
First retain the mode and exit with no effect promise. -/

public section

namespace SSA.BasePreservation.RootBeta.Proofs

open Nom Ref SSA.Std BaseStructure SepAlg

variable {N : Type} [DecidableEq N] [Infinite N] {S : Specs (model N)} {Γ : Ctx sig}
  {A : sig.Ty} {l k k' : sig.LTy} {L : LTyR (model N) Γ l} {μ : Mode} {ε : Fx}

abbrev D (S : Specs (model N)) := Der S (HeapTypicality.effects N)

private def Body (S : Specs (model N)) (m : Mode) (L : LTyR (model N) Γ l) :
    {k : sig.LTy} → RTm (model N) Γ l (.lab k) → LTyR (model N) Γ k → Prop
  | _, .lam r, .arr _ P _ => ∀ v, D S (.reg m L (r.subst₁ v) (P.subst v) Fx.none)
  | _, _, _ => True

private def Test (S : Specs (model N)) : Judg (model N) (HeapTypicality.effects N) → Prop
  | .lab m L t M => Body S m L t M
  | _ => True

private theorem body {j} (d : D S j) : Test S j := by
  induction d
  all_goals try exact trivial
  case lam h _ =>
    intro v
    have a := der_single (heapSubst N) h rfl v
    simp only [subst, ctx, LTyR.substS_wk_cons, LTyR.substS_id] at a
    refine .subEffectReg (.conseq a ?_) (Fx.le_none _)
    intro γ w hw
    simp only [Assn.substS, Assn.map, Model.substEnv_cons, Model.substEnv_id]
    exact hw
  case subLab t _ sub ih =>
    cases t <;> try exact trivial
    cases sub with
    | arr hp _ => exact fun v => .conseq (ih v) (fun γ _ hw => hp _ hw)
  case narrowLab M t _ sub ih =>
    cases t <;> try exact trivial
    cases M
    exact fun v => .narrowReg (ih v) sub
  case meet M M' t _ _ ih ik =>
    cases t <;> try exact trivial
    cases M; cases M'
    exact fun v => .or (ih v) (ik v)
  case exLab M t _ ih =>
    cases t <;> try exact trivial
    cases M with
    | arr _ P _ =>
      intro v
      have h := ih (v.ren Ren.wk)
      rw [subst₁_wk] at h
      refine .conseq (.exReg h) ?_
      rintro γ w ⟨a, ha⟩
      refine ⟨a, ?_⟩
      change w ∈ P.sat ((γ, a), (model N).val (v.ren Ren.wk) (γ, a))
      rwa [Model.val_wk']
  case frameLab M t _ F ih =>
    cases t <;> try exact trivial
    cases M
    exact fun v => .frameReg (ih v) F
  case thenLab M t _ φ ih =>
    cases t <;> try exact trivial
    cases M
    exact fun v => .subEffectReg (.thenReg (ih v) φ) (Fx.le_none _)
  case forgetLab M t _ ih =>
    cases t <;> try exact trivial
    cases M
    exact fun v => .forgetReg (ih v)
  case eqEffectLab M₀ M t _ _ he _ _ ih _ _ =>
    cases t <;> try exact trivial
    cases M₀; cases M
    simp only [LTyR.set] at he
    injection he with _ e _
    cases e
    exact ih

theorem apply_lam {P : Assn (model N) (A :: Γ)} {φ : Fx} {r : RTm (model N) (A :: Γ) l .reg}
    (d : D S (.lab μ L (.lam r) (.arr A P φ))) (v : Tm sig .pure Γ A) :
    D S (.reg μ L (r.subst₁ v) (P.subst v) φ) := by
  have a := body d v
  have h := Der.app (𝓔 := HeapTypicality.effects N) (ε := φ) (toMode_lab d (Mode.Below.part _)) v (Fx.le_refl φ)
  exact .eqEffectReg a (.symmReg (.arrBeta h (toMode_reg a (Mode.Below.part _)))) h

end SSA.BasePreservation.RootBeta.Proofs
