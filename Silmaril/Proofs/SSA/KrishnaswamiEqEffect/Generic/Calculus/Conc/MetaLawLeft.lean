module

public import Silmaril.SSA.KrishnaswamiEqEffect.Generic.Calculus.Conc.MetaBetaLab.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Conc.MetaLawLeft.Thms

/-!
Neel Krishnaswami, *ssa-v2*, `lean/SSA/Generic/Calculus/Conc/MetaLawLeft.lean`
at `a743ddf418004dd17b504a146be59e99a84b64d5`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Va743ddf4

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Ref (CRuleD16)
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {T : ThrModel I 𝒩} {𝓔 : CEffAlg T} {𝒪 : Specified.Ref.OpSpecs T} {Ax : CAx T}
  {Γ : Ctx S}
      {ξ : Comp Γ}

section Laws

variable {R : Bool → CRuleD16 → Prop} {μ : Mode} {l : S.LTy} {L : LTyR T.parts Γ l}
  {t : CTm T Γ ξ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}

theorem GenReg.proof_observe_beta_aux (hS : ∀ c, c.isGen = true → R false c)
    (hE : ∀ b, ¬ R b .eqEffectReg) (hE' : ∀ b, ¬ R b .eqEffectLab)
    (h : GenReg 𝒪 Ax R (CDerOn 𝒪 𝓔 Ax R) μ L t P ε) :
    ∀ {A : S.Ty} (Q : Assn I (A :: Γ)) (r : CTm T (A :: Γ) ξ.g l .reg) (e : Tm S .pure Γ A)
      (P' : CAssn T Γ), t = .observe A Q r → P'.Entails P →
      P'.Entails ((liftA T (Q.subst e)).star .top) →
      CDerOn 𝒪 𝓔 Ax R (.reg μ L (r.gsubst₁ e) P' ε) := by
  induction h with
  | rule c hR hc hs hμ hL hP hle =>
    intro A Q r e P' ht hP' hQ
    subst ht
    obtain ⟨e₀, F, ε₀, rfl, rfl, hf, h₀⟩ := CStep.observe_inv hc hs
    have h₁ := h₀.subst_typing (hS _ rfl) hE hE' trivial (MSubst.gone e)
    simp only [Vff77e904.Ref.CJudg.subst, MSubst.gone] at h₁
    erw [LTyR.substS_wk_cons, LTyR.substS_id, Vff77e904.Ref.CEffAlg.subst_wk_cons, 𝓔.subst_id] at h₁
    refine h₁.block_reg hS hμ hL (fun γ w hw => ?_)
      (𝓔.le_trans (Vff77e904.Ref.CEffAlg.le_seq_right _ _ _) (𝓔.le_conseq hle hP'))
    have hw₀ := hP γ (hP' γ hw)
    refine ⟨?_, ?_⟩
    · show w ∈ ((liftA T (Q.subst e₀)).star F).sat (T.parts.substEnv (Subst.id _) γ)
      rw [T.parts.substEnv_id]
      exact hw₀
    · show T.parts.val e γ = T.parts.val e₀ (T.parts.substEnv (Subst.id _) γ)
      rw [T.parts.substEnv_id]
      exact val_eq_of_functional (hf γ ⟨w, hw₀⟩) (hQ γ hw) hw₀
  | or _ _ hP ih₁ ih₂ =>
    intro A Q r e P' ht hP' hQ
    exact .conseq (hS _ rfl) _ (.or (hS _ rfl) _
      (ih₁ Q r e (P'.and _) ht (fun _ _ hw => hw.2) fun γ _ hw => hQ γ hw.1)
      (ih₂ Q r e (P'.and _) ht (fun _ _ hw => hw.2) fun γ _ hw => hQ γ hw.1))
      fun γ w hw => (hP γ (hP' γ hw)).imp (fun h => ⟨hw, h⟩) fun h => ⟨hw, h⟩
  | @ex Γ ξ l μ L t B P P₀ ε _ hP ih =>
    intro A Q r e P' ht hP' hQ
    subst ht
    have h' := ih (Q.ren Ren.wk.lift) (r.ren MRen.wkG.liftG) (e.ren Ren.wk) (P'.wk.and P₀) rfl
      (fun _ _ hw => hw.2) fun γ w hw => by
        obtain ⟨q, f, hq, hf, hj⟩ := hQ γ.1 hw.1
        refine ⟨q, f, ⟨?_, hq.2⟩, hf, hj⟩
        show q.1.1 ∈ Q.sat (I.renEnv Ren.wk.lift (γ, I.val (e.ren Ren.wk) γ))
        obtain ⟨γ, y⟩ := γ
        rw [I.renEnv_lift, I.val_ren, I.renEnv_wk]
        exact hq.1
    rw [CTm.gsubst₁_wkG] at h'
    exact .conseq (hS _ rfl) _ (.exReg (hS _ rfl) _ h') fun γ w hw => by
      obtain ⟨y, hy⟩ := hP γ (hP' γ hw)
      exact ⟨y, hw, hy⟩
  | bot hP =>
    intro A Q r e P' _ hP' _
    exact .of_bot hS fun γ _ hw => hP γ (hP' γ hw)

theorem GenReg.proof_observe_discard_aux (hS : ∀ c, c.isGen = true → R false c)
    (hE : ∀ b, ¬ R b .eqEffectReg) (hE' : ∀ b, ¬ R b .eqEffectLab)
    (h : GenReg 𝒪 Ax R (CDerOn 𝒪 𝓔 Ax R) μ L t P ε) :
    ∀ {A : S.Ty} (Q : Assn I (A :: Γ)) (r : CTm T Γ ξ l .reg) (P' : CAssn T Γ),
      t = .observe A Q r.wkG → P'.Entails P → CDerOn 𝒪 𝓔 Ax R (.reg μ L r P' ε) := by
  induction h with
  | rule c hR hc hs hμ hL hP hle =>
    intro A Q r P' ht hP'
    subst ht
    obtain ⟨e₀, F, ε₀, rfl, rfl, hf, h₀⟩ := CStep.observe_inv hc hs
    have h₁ := h₀.subst_typing (hS _ rfl) hE hE' trivial (MSubst.gone e₀)
    simp only [Vff77e904.Ref.CJudg.subst, MSubst.gone] at h₁
    erw [LTyR.substS_wk_cons, LTyR.substS_id, Vff77e904.Ref.CEffAlg.subst_wk_cons, 𝓔.subst_id] at h₁
    have h₂ : CDerOn 𝒪 𝓔 Ax R (.reg _ _ (r.wkG.gsubst₁ e₀) _ ε₀) := h₁
    rw [CTm.wkG_gsubst₁] at h₂
    refine h₂.block_reg hS hμ hL (fun γ w hw => ?_)
      (𝓔.le_trans (Vff77e904.Ref.CEffAlg.le_seq_right _ _ _) (𝓔.le_conseq hle hP'))
    have hw₀ := hP γ (hP' γ hw)
    refine ⟨?_, ?_⟩
    · show w ∈ ((liftA T (Q.subst e₀)).star F).sat (T.parts.substEnv (Subst.id _) γ)
      rw [T.parts.substEnv_id]
      exact hw₀
    · show T.parts.val e₀ γ = T.parts.val e₀ (T.parts.substEnv (Subst.id _) γ)
      rw [T.parts.substEnv_id]
  | or _ _ hP ih₁ ih₂ =>
    intro A Q r P' ht hP'
    exact .conseq (hS _ rfl) _ (.or (hS _ rfl) _
      (ih₁ Q r (P'.and _) ht fun _ _ hw => hw.2) (ih₂ Q r (P'.and _) ht fun _ _ hw => hw.2))
      fun γ w hw => (hP γ (hP' γ hw)).imp (fun h => ⟨hw, h⟩) fun h => ⟨hw, h⟩
  | @ex Γ ξ l μ L t B P P₀ ε _ hP ih =>
    intro A Q r P' ht hP'
    subst ht
    have h' := ih (Q.ren Ren.wk.lift) r.wkG (P'.wk.and P₀) (by
      show CTm.observe A _ ((r.ren MRen.wkG).ren MRen.wkG.liftG) =
        CTm.observe A _ ((r.ren MRen.wkG).ren MRen.wkG)
      rw [CTm.ren_ren, CTm.ren_ren]
      rfl) fun _ _ hw => hw.2
    exact .conseq (hS _ rfl) _ (.exReg (hS _ rfl) _ h') fun γ w hw => by
      obtain ⟨y, hy⟩ := hP γ (hP' γ hw)
      exact ⟨y, hw, hy⟩
  | bot hP =>
    intro A Q r P' _ hP'
    exact .of_bot hS fun γ _ hw => hP γ (hP' γ hw)

end Laws

end Ref

end SSA.Va743ddf4
