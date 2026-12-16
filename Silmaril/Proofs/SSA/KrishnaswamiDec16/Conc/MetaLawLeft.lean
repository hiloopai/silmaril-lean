module

public import Silmaril.SSA.KrishnaswamiRevised.Conc.MetaLawLeft.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.MetaBetaLab.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaLawLeft.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {𝓔 : CEffAlgD16 T} {Sg : SpecsD16 I} {Ax : CAxD16 T} {Γ : Ctx S}

theorem CEffAlgD16.proof_le_seq_right (P : CAssnD16 T Γ) (g ε : 𝓔.E Γ) : 𝓔.le P ε (𝓔.seq g ε) :=
  𝓔.le_trans (𝓔.one_seq' P ε) (𝓔.seq_mono (𝓔.one_le P g) (𝓔.le_refl P ε))

theorem proof_val_eq_of_functionalD16 {A : S.Ty} {P : AssnD16 I (A :: Γ)} {γ : I.env Γ}
    (hf : (P.fam γ).Functional) {e e₀ : Tm S .pure Γ A} {F F₀ : CAssnD16 T Γ} {w : LPart 𝔸 W T.Fml}
    (h : w ∈ ((liftAD16 T (P.subst e)).star F).sat γ)
    (h₀ : w ∈ ((liftAD16 T (P.subst e₀)).star F₀).sat γ) : T.parts.val e γ = T.parts.val e₀ γ := by
  obtain ⟨q, f, hq, -, hj⟩ := h
  obtain ⟨q', f', hq', -, hj'⟩ := h₀
  rw [T.val_eq, T.val_eq]
  exact hf (join_comm (lpart_join_iff.1 hj).1) (join_comm (lpart_join_iff.1 hj').1) hq.1 hq'.1

theorem FmlInD16.proof_subst_id (Q : FmlInD16 T Γ) : Q.subst (Subst.id Γ) = Q :=
  FmlInD16.ext' (fun δ => by
    show Q.at (I.substEnv (Subst.id Γ) δ) = Q.at δ
    rw [I.substEnv_id]) rfl

theorem CTmD16.proof_subst_id {l : S.LTy} {K : S.CTy} (t : CTmD16 T Γ l K) : t.subst (Subst.id Γ) = t := by
  induction t <;>
    simp_all [CTmD16.subst, Subst.lift_id, Tm.subst_id, AssnD16.substS_id, FmlInD16.proof_subst_id]

theorem CTmD16.proof_wk_subst₁ {l : S.LTy} {K : S.CTy} {A : S.Ty} (r : CTmD16 T Γ l K)
    (v : Tm S .pure Γ A) : (r.wk (A := A)).subst₁ v = r := by
  rw [CTmD16.subst₁, CTmD16.wk_eq_subst, CTmD16.subst_subst, Subst.wk_comp_cons, CTmD16.proof_subst_id]

section Laws

variable {R : Bool → CRuleD16 → Prop} {μ : Mode} {l : S.LTy} {L : LTyRD16 T.parts Γ l}
  {t : CTmD16 T Γ l .reg} {P : CAssnD16 T Γ} {ε : 𝓔.E Γ}

theorem GenRegD16.proof_observe_beta_aux (hS : ∀ c, c.isGen = true → R false c)
    (hE : ¬ R false .eqEffectReg) (hE' : ¬ R false .eqEffectLab)
    (h : GenRegD16 Sg Ax R (CDerOnD16 Sg 𝓔 Ax R) μ L t P ε) :
    ∀ {A : S.Ty} (Q : AssnD16 I (A :: Γ)) (r : CTmD16 T (A :: Γ) l .reg) (e : Tm S .pure Γ A)
      (P' : CAssnD16 T Γ), t = .observe A Q r → P'.Entails P →
      P'.Entails ((liftAD16 T (Q.subst e)).star .top) →
      CDerOnD16 Sg 𝓔 Ax R (.reg μ L (r.subst₁ e) P' ε) := by
  induction h with
  | rule c hR hc hs hμ hL hP hle =>
    intro A Q r e P' ht hP' hQ
    subst ht
    obtain ⟨e₀, F, ε₀, rfl, rfl, hf, h₀⟩ := CStepD16.observe_inv hc hs
    have h₁ := h₀.subst_typing (hS _ rfl) hE hE' trivial ((Subst.id _).cons e)
    simp only [CJudgD16.subst] at h₁
    rw [LTyRD16.substS_wk_cons, LTyRD16.substS_id, CEffAlgD16.subst_wk_cons, 𝓔.subst_id] at h₁
    refine h₁.block_reg hS hμ hL (fun γ w hw => ?_)
      (𝓔.le_trans (CEffAlgD16.proof_le_seq_right _ _ _) (𝓔.le_conseq hle hP'))
    have hw₀ := hP γ (hP' γ hw)
    refine ⟨?_, ?_⟩
    · show w ∈ ((liftAD16 T (Q.subst e₀)).star F).sat (T.parts.substEnv (Subst.id _) γ)
      rw [T.parts.substEnv_id]
      exact hw₀
    · show T.parts.val e γ = T.parts.val e₀ (T.parts.substEnv (Subst.id _) γ)
      rw [T.parts.substEnv_id]
      exact proof_val_eq_of_functionalD16 (hf γ ⟨w, hw₀⟩) (hQ γ hw) hw₀
  | or _ _ hP ih₁ ih₂ =>
    intro A Q r e P' ht hP' hQ
    exact .conseq (hS _ rfl) _ (.or (hS _ rfl) _
      (ih₁ Q r e (P'.and _) ht (fun _ _ hw => hw.2) fun γ _ hw => hQ γ hw.1)
      (ih₂ Q r e (P'.and _) ht (fun _ _ hw => hw.2) fun γ _ hw => hQ γ hw.1))
      fun γ w hw => (hP γ (hP' γ hw)).imp (fun h => ⟨hw, h⟩) fun h => ⟨hw, h⟩
  | @ex Γ l μ L t B P P₀ ε _ hP ih =>
    intro A Q r e P' ht hP' hQ
    subst ht
    have h' := ih (Q.ren Ren.wk.lift) (r.ren Ren.wk.lift) (e.ren Ren.wk) (P'.wk.and P₀) rfl
      (fun _ _ hw => hw.2) fun γ w hw => by
        obtain ⟨q, f, hq, hf, hj⟩ := hQ γ.1 hw.1
        refine ⟨q, f, ⟨?_, hq.2⟩, hf, hj⟩
        show q.1.1 ∈ Q.sat (I.renEnv Ren.wk.lift (γ, I.val (e.ren Ren.wk) γ))
        obtain ⟨γ, y⟩ := γ
        rw [I.renEnv_lift, I.val_ren, I.renEnv_wk]
        exact hq.1
    rw [CTmD16.subst₁_wk] at h'
    exact .conseq (hS _ rfl) _ (.exReg (hS _ rfl) _ h') fun γ w hw => by
      obtain ⟨y, hy⟩ := hP γ (hP' γ hw)
      exact ⟨y, hw, hy⟩
  | bot hP =>
    intro A Q r e P' _ hP' _
    exact .of_bot hS fun γ _ hw => hP γ (hP' γ hw)

theorem GenRegD16.proof_observe_discard_aux (hS : ∀ c, c.isGen = true → R false c)
    (hE : ¬ R false .eqEffectReg) (hE' : ¬ R false .eqEffectLab)
    (h : GenRegD16 Sg Ax R (CDerOnD16 Sg 𝓔 Ax R) μ L t P ε) :
    ∀ {A : S.Ty} (Q : AssnD16 I (A :: Γ)) (r : CTmD16 T Γ l .reg) (P' : CAssnD16 T Γ),
      t = .observe A Q r.wk → P'.Entails P → CDerOnD16 Sg 𝓔 Ax R (.reg μ L r P' ε) := by
  induction h with
  | rule c hR hc hs hμ hL hP hle =>
    intro A Q r P' ht hP'
    subst ht
    obtain ⟨e₀, F, ε₀, rfl, rfl, hf, h₀⟩ := CStepD16.observe_inv hc hs
    have h₁ := h₀.subst_typing (hS _ rfl) hE hE' trivial ((Subst.id _).cons e₀)
    simp only [CJudgD16.subst] at h₁
    rw [LTyRD16.substS_wk_cons, LTyRD16.substS_id, CEffAlgD16.subst_wk_cons, 𝓔.subst_id] at h₁
    have h₂ : CDerOnD16 Sg 𝓔 Ax R (.reg _ _ (r.wk.subst₁ e₀) _ ε₀) := h₁
    rw [CTmD16.proof_wk_subst₁] at h₂
    refine h₂.block_reg hS hμ hL (fun γ w hw => ?_)
      (𝓔.le_trans (CEffAlgD16.proof_le_seq_right _ _ _) (𝓔.le_conseq hle hP'))
    have hw₀ := hP γ (hP' γ hw)
    refine ⟨?_, ?_⟩
    · show w ∈ ((liftAD16 T (Q.subst e₀)).star F).sat (T.parts.substEnv (Subst.id _) γ)
      rw [T.parts.substEnv_id]
      exact hw₀
    · show T.parts.val e₀ γ = T.parts.val e₀ (T.parts.substEnv (Subst.id _) γ)
      rw [T.parts.substEnv_id]
  | or _ _ hP ih₁ ih₂ =>
    intro A Q r P' ht hP'
    exact .conseq (hS _ rfl) _ (.or (hS _ rfl) _
      (ih₁ Q r (P'.and _) ht fun _ _ hw => hw.2) (ih₂ Q r (P'.and _) ht fun _ _ hw => hw.2))
      fun γ w hw => (hP γ (hP' γ hw)).imp (fun h => ⟨hw, h⟩) fun h => ⟨hw, h⟩
  | @ex Γ l μ L t B P P₀ ε _ hP ih =>
    intro A Q r P' ht hP'
    subst ht
    have h' := ih (Q.ren Ren.wk.lift) r.wk (P'.wk.and P₀) (by
      show CTmD16.observe A _ (r.wk.ren Ren.wk.lift) = CTmD16.observe A _ (r.wk.ren Ren.wk)
      rw [CTmD16.ren_ren, CTmD16.ren_ren]
      rfl) fun _ _ hw => hw.2
    exact .conseq (hS _ rfl) _ (.exReg (hS _ rfl) _ h') fun γ w hw => by
      obtain ⟨y, hy⟩ := hP γ (hP' γ hw)
      exact ⟨y, hw, hy⟩
  | bot hP =>
    intro A Q r P' _ hP'
    exact .of_bot hS fun γ _ hw => hP γ (hP' γ hw)

end Laws

end Ref

end SSA
