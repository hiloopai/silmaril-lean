module

public import Silmaril.SSA.KrishnaswamiValidity.Conc.MetaLawLeft.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.MetaBetaLab.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/MetaLawLeft.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

public section

namespace SSA.Designated

open _root_.SSA.Ref

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {T : ThrModel I 𝒩} {𝓔 : CEffAlg T} {Sg : Specs I} {Ax : CAx T}
  {Γ : Ctx S}
      {ξ : Comp Γ}

theorem CEffAlg.proof_le_seq_right (P : CAssn T Γ) (g ε : 𝓔.E Γ) : 𝓔.le P ε (𝓔.seq g ε) :=
  𝓔.le_trans (𝓔.one_seq' P ε) (𝓔.seq_mono (𝓔.one_le P g) (𝓔.le_refl P ε))

theorem proof_val_eq_of_functional {A : S.Ty} {P : Assn I (A :: Γ)} {γ : I.env Γ}
    (hf : (P.fam γ).Functional) {e e₀ : Tm S .pure Γ A} {F F₀ : CAssn T Γ} {w : LPart 𝔸 W T.Fml}
    (h : w ∈ ((liftA T (P.subst e)).star F).sat γ)
    (h₀ : w ∈ ((liftA T (P.subst e₀)).star F₀).sat γ) : T.parts.val e γ = T.parts.val e₀ γ := by
  obtain ⟨q, f, hq, -, hj⟩ := h
  obtain ⟨q', f', hq', -, hj'⟩ := h₀
  rw [T.val_eq, T.val_eq]
  exact hf (join_comm (lpart_join_iff.1 hj).1) (join_comm (lpart_join_iff.1 hj').1) hq.1 hq'.1

theorem FmlIn.proof_subst_id (Q : FmlIn T Γ) : Q.subst (Subst.id Γ) = Q :=
  FmlIn.ext' (fun δ => by
    show Q.at (I.substEnv (Subst.id Γ) δ) = Q.at δ
    rw [I.substEnv_id]) rfl

theorem CTm.proof_subst_id {l : S.LTy} {K : S.CTy} (t : CTm T Γ ξ l K) : t.subst (MSubst.id ξ) = t := by
  induction t <;>
    simp_all [CTm.subst, MSubst.liftC_id, MSubst.liftG_id, Subst.lift_id, Tm.subst_id,
      Assn.substS_id, FmlIn.proof_subst_id]

theorem CTm.proof_wkG_gsubst₁ {l : S.LTy} {K : S.CTy} {A : S.Ty} (r : CTm T Γ ξ l K)
    (e : Tm S .pure Γ A) : (r.wkG (A := A)).gsubst₁ e = r := by
  rw [CTm.gsubst₁, CTm.wkG_eq_subst, CTm.subst_subst, MSubst.gone, MSubst.wkG_comp_consG,
    CTm.proof_subst_id]

theorem CTm.proof_gsubst₁_wkG {l : S.LTy} {A B : S.Ty} (r : CTm T (A :: Γ) ξ.g l .reg)
    (e : Tm S .pure Γ A) :
    (r.ren (MRen.wkG (A := B)).liftG).gsubst₁ (e.ren Ren.wk) = (r.gsubst₁ e).wkG := by
  rw [CTm.wkG_eq_subst (r.gsubst₁ e), CTm.subst_gsubst₁, MSubst.wkG_eq_ofRen, MSubst.liftG_ofRen,
    CTm.subst_ofRen, MSubst.ofRen_all, Tm.subst_ofRen, MRen.wkG_all]

section Laws

variable {R : Bool → CRuleD16 → Prop} {μ : Mode} {l : S.LTy} {L : LTyR T.parts Γ l}
  {t : CTm T Γ ξ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}

theorem GenReg.proof_observe_beta_aux (hS : ∀ c, c.isGen = true → R false c)
    (hE : ¬ R false .eqEffectReg) (hE' : ¬ R false .eqEffectLab)
    (h : GenReg Sg Ax R (CDerOn Sg 𝓔 Ax R) μ L t P ε) :
    ∀ {A : S.Ty} (Q : Assn I (A :: Γ)) (r : CTm T (A :: Γ) ξ.g l .reg) (e : Tm S .pure Γ A)
      (P' : CAssn T Γ), t = .observe A Q r → P'.Entails P →
      P'.Entails ((liftA T (Q.subst e)).star .top) →
      CDerOn Sg 𝓔 Ax R (.reg μ L (r.gsubst₁ e) P' ε) := by
  induction h with
  | rule c hR hc hs hμ hL hP hle =>
    intro A Q r e P' ht hP' hQ
    subst ht
    obtain ⟨e₀, F, ε₀, rfl, rfl, hf, h₀⟩ := CStep.observe_inv hc hs
    have h₁ := h₀.subst_typing (hS _ rfl) hE hE' trivial (MSubst.gone e)
    simp only [CJudg.subst, MSubst.gone] at h₁
    erw [LTyR.substS_wk_cons, LTyR.substS_id, CEffAlg.subst_wk_cons, 𝓔.subst_id] at h₁
    refine h₁.block_reg hS hμ hL (fun γ w hw => ?_)
      (𝓔.le_trans (CEffAlg.proof_le_seq_right _ _ _) (𝓔.le_conseq hle hP'))
    have hw₀ := hP γ (hP' γ hw)
    refine ⟨?_, ?_⟩
    · show w ∈ ((liftA T (Q.subst e₀)).star F).sat (T.parts.substEnv (Subst.id _) γ)
      rw [T.parts.substEnv_id]
      exact hw₀
    · show T.parts.val e γ = T.parts.val e₀ (T.parts.substEnv (Subst.id _) γ)
      rw [T.parts.substEnv_id]
      exact proof_val_eq_of_functional (hf γ ⟨w, hw₀⟩) (hQ γ hw) hw₀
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
    rw [CTm.proof_gsubst₁_wkG] at h'
    exact .conseq (hS _ rfl) _ (.exReg (hS _ rfl) _ h') fun γ w hw => by
      obtain ⟨y, hy⟩ := hP γ (hP' γ hw)
      exact ⟨y, hw, hy⟩
  | bot hP =>
    intro A Q r e P' _ hP' _
    exact .of_bot hS fun γ _ hw => hP γ (hP' γ hw)

theorem GenReg.proof_observe_discard_aux (hS : ∀ c, c.isGen = true → R false c)
    (hE : ¬ R false .eqEffectReg) (hE' : ¬ R false .eqEffectLab)
    (h : GenReg Sg Ax R (CDerOn Sg 𝓔 Ax R) μ L t P ε) :
    ∀ {A : S.Ty} (Q : Assn I (A :: Γ)) (r : CTm T Γ ξ l .reg) (P' : CAssn T Γ),
      t = .observe A Q r.wkG → P'.Entails P → CDerOn Sg 𝓔 Ax R (.reg μ L r P' ε) := by
  induction h with
  | rule c hR hc hs hμ hL hP hle =>
    intro A Q r P' ht hP'
    subst ht
    obtain ⟨e₀, F, ε₀, rfl, rfl, hf, h₀⟩ := CStep.observe_inv hc hs
    have h₁ := h₀.subst_typing (hS _ rfl) hE hE' trivial (MSubst.gone e₀)
    simp only [CJudg.subst, MSubst.gone] at h₁
    erw [LTyR.substS_wk_cons, LTyR.substS_id, CEffAlg.subst_wk_cons, 𝓔.subst_id] at h₁
    have h₂ : CDerOn Sg 𝓔 Ax R (.reg _ _ (r.wkG.gsubst₁ e₀) _ ε₀) := h₁
    rw [CTm.proof_wkG_gsubst₁] at h₂
    refine h₂.block_reg hS hμ hL (fun γ w hw => ?_)
      (𝓔.le_trans (CEffAlg.proof_le_seq_right _ _ _) (𝓔.le_conseq hle hP'))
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

end SSA.Designated
