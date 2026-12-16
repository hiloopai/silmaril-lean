module

public import Silmaril.Proofs.SSA.BasePreservation.RootBeta.Arrow

/-! Retain the mode and grade at every structural rule, including read-only invariance. -/

public section

namespace SSA.BasePreservation.RootBeta.Proofs

open Nom Ref SSA.Std BaseStructure SepAlg

variable {N : Type} [DecidableEq N] [Infinite N] {S : Specs (model N)} {Γ : Ctx sig}
  {A : sig.Ty} {l k k' : sig.LTy} {L : LTyR (model N) Γ l} {μ : Mode} {ε : Fx}

variable {P : Assn (model N) Γ} {r s : RTm (model N) Γ l .reg}

private inductive Reduces : RTm (model N) Γ l .reg → RTm (model N) Γ l .reg → Prop
  | value {r s : RTm (model N) Γ l .reg} : RegBeta r s → valueHead r → Reduces r s
  | arrow {A : sig.Ty} (r : RTm (model N) (A :: Γ) l .reg) (v : Tm sig .pure Γ A) :
      Reduces (.app (.lam r) v) (r.subst₁ v)

private theorem lift (b : Reduces r s) (A : sig.Ty) : Reduces (r.wk (A := A)) s.wk := by
  cases b with
  | value b h => exact .value (regBeta_wk b A) (by cases b <;> exact h)
  | arrow => rw [← subst₁_wk]; exact .arrow _ _

private theorem equation (b : Reduces r s) (d : D S (.reg μ L r P ε)) (h : D S (.reg μ L s P ε)) :
    D S (.eqReg L r s P) := by
  have f := toMode_reg d (Mode.Below.part _)
  have g := toMode_reg h (Mode.Below.part _)
  cases b with
  | arrow => exact .arrBeta f g
  | value b hx =>
    cases b with
    | let_ => exact .letBeta f g
    | prod => exact .prodBeta f g
    | inl => exact .sumBetaL f g
    | inr => exact .sumBetaR f g
    | slet => exact hx.elim

private def Stable (S : Specs (model N)) : Judg (model N) (HeapTypicality.effects N) → Prop
  | .reg μ L r P ε => ∀ s, Reduces r s → D S (.reg μ L s P ε)
  | _ => True

private theorem stable {j} (d : D S j) : Stable S j := by
  induction d
  all_goals try exact trivial
  all_goals intro s b
  case conseq h ih => exact .conseq (ih s b) h
  case narrowReg h ih => exact .narrowReg (ih s b) h
  case subEffectReg h ih => exact .subEffectReg (ih s b) h
  case or ih ik => exact .or (ih s b) (ik s b)
  case exReg ih => exact .exReg (ih _ (lift b _))
  case bot => exact .bot
  case frameReg F ih => exact .frameReg (ih s b) F
  case thenReg δ ih => exact .thenReg (ih s b) δ
  case roInv hr G F δ ih => exact .roInv (ih s b) hr G F δ
  case forgetReg ih => exact .forgetReg (ih s b)
  case eqEffectReg d e t ih _ _ =>
    have h := ih s b
    exact .eqEffectReg h (.transReg (.symmReg (equation b d h)) e) t
  all_goals cases b
  case app.arrow v h _ t _ => exact .subEffectReg (apply_lam t v) h
  all_goals try contradiction
  all_goals rename_i guard c; clear guard
  all_goals cases c
  case let_.value.let_ d _ =>
    refine beta_one (heapSubst N) _ ?_ d
    exact fun _ _ _ => rfl
  case letpair.value.prod d _ => exact beta_two (heapSubst N) _ _ d
  case case.value.inl d _ _ _ =>
    refine .subEffectReg (beta_one (heapSubst N) _ ?_ d) (Fx.both_le_left _ _)
    intro γ _ _
    simp only [Assn.inlTop, Assn.subst, Assn.pure, Set.mem_ofPred_eq, Model.val]
  case case.value.inr d _ _ =>
    refine .subEffectReg (beta_one (heapSubst N) _ ?_ d) (Fx.both_le_right _ _)
    intro γ _ _
    simp only [Assn.inrTop, Assn.subst, Assn.pure, Set.mem_ofPred_eq, Model.val]

theorem value (b : RegBeta r s) (hv : valueHead r) (d : D S (.reg μ L r P ε)) :
    D S (.reg μ L s P ε) ∧ D S (.eqReg L r s P) := by
  have h := stable d s (.value b hv)
  exact ⟨h, equation (.value b hv) d h⟩

theorem arrow {r : RTm (model N) (A :: Γ) l .reg} {v : Tm sig .pure Γ A}
    (d : D S (.reg μ L (.app (.lam r) v) P ε)) :
    D S (.reg μ L (r.subst₁ v) P ε) ∧ D S (.eqReg L (.app (.lam r) v) (r.subst₁ v) P) := by
  have h := stable d _ (.arrow r v)
  exact ⟨h, equation (.arrow r v) d h⟩

end SSA.BasePreservation.RootBeta.Proofs
