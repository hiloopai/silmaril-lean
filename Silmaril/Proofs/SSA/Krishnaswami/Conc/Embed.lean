module

public import Silmaril.SSA.Krishnaswami.Conc.Embed.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/Embed.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.Model 𝔸 S W}

open Ref

theorem LAx.proof_leqv {Γ : Ctx S} {L : S.LTy} {P : S.CTy} {u u' : LTm S Γ L P} (h : LAx u u') :
    LEqv u u' := by
  cases h with
  | arr_beta r v => exact .arr_beta r v
  | arr_eta t => exact .arr_eta t
  | fst_pair t s => exact .fst_pair t s
  | snd_pair t s => exact .snd_pair t s
  | pair_eta t => exact .pair_eta t
  | top_eta t => exact .top_eta t
  | letpair_beta v w r => exact .letpair_beta v w r
  | letpair_eta v r => exact .letpair_eta v r
  | case_beta_l v r₁ r₂ => exact .case_beta_l v r₁ r₂
  | case_beta_r v r₁ r₂ => exact .case_beta_r v r₁ r₂
  | case_eta v r => exact .case_eta v r
  | zero_eta v r => exact .zero_eta v r
  | let_beta v r => exact .let_beta v r
  | slet_beta t u => exact .slet_beta t u
  | fix_beta s t => exact .fix_beta s t
  | fix_nat s u t => exact .fix_nat s u t
  | fix_diag s t => exact .fix_diag s t

namespace Ref

variable {T : ThrModel I} {𝓔 : CEffAlg T} {Sg : Specs I} {Ax : CAx T} {Γ : Ctx S} {l : S.LTy}

theorem _root_.SSA.LAx.proof_cder_reg {r r' : LTm S Γ l .reg} (h : LAx r r') {b : Bool}
    {L : LTyR T.parts Γ l} {P : CAssn T Γ} {ε ε' : 𝓔.E Γ}
    (h₁ : CDer Sg 𝓔 Ax (.reg .part L (r.emb T) P ε))
    (h₂ : CDer Sg 𝓔 Ax (.reg .part L (r'.emb T) P ε')) :
    CDer Sg 𝓔 Ax (.eqReg b L (r.emb T) (r'.emb T) P) := by
  cases h with
  | arr_beta r v =>
    simp only [LTm.emb, LTm.emb_subst] at h₁ h₂ ⊢
    exact .arrBeta h₁ h₂
  | letpair_beta v w r =>
    simp only [LTm.emb, LTm.emb_subst] at h₁ h₂ ⊢
    exact .prodBeta h₁ h₂
  | letpair_eta v r =>
    simp only [LTm.emb, LTm.emb_subst] at h₁ h₂ ⊢
    exact .prodEta h₁ h₂
  | case_beta_l v r₁ r₂ =>
    simp only [LTm.emb, LTm.emb_subst] at h₁ h₂ ⊢
    exact .sumBetaL h₁ h₂
  | case_beta_r v r₁ r₂ =>
    simp only [LTm.emb, LTm.emb_subst] at h₁ h₂ ⊢
    exact .sumBetaR h₁ h₂
  | case_eta v r =>
    simp only [LTm.emb, LTm.emb_subst] at h₁ h₂ ⊢
    exact .sumEta h₁ h₂
  | zero_eta v r => exact .zeroEta v h₁ h₂
  | let_beta v r =>
    simp only [LTm.emb, LTm.emb_subst] at h₁ h₂ ⊢
    exact .letBeta h₁ h₂
  | slet_beta t u =>
    simp only [LTm.emb, LTm.emb_ssubst] at h₁ h₂ ⊢
    exact .stoupBetaReg h₁ h₂

theorem _root_.SSA.LAx.proof_cder_lab {k : S.LTy} {t t' : LTm S Γ l (.lab k)} (h : LAx t t') {b : Bool}
    {L : LTyR T.parts Γ l} {M : LTyR T.parts Γ k}
    (h₁ : CDer Sg 𝓔 Ax (.lab .part L (t.emb T) M))
    (h₂ : CDer Sg 𝓔 Ax (.lab .part L (t'.emb T) M)) :
    CDer Sg 𝓔 Ax (.eqLab b L (t.emb T) (t'.emb T) M) := by
  cases h with
  | arr_eta t =>
    simp only [LTm.emb, LTm.emb_ren] at h₁ h₂ ⊢
    exact .arrEta h₁ h₂
  | fst_pair t s => exact .andBeta1 h₁ h₂
  | snd_pair t s => exact .andBeta2 h₁ h₂
  | pair_eta t => exact .andEta h₁ h₂
  | top_eta t => exact .topEta h₁ h₂
  | slet_beta t u =>
    simp only [LTm.emb, LTm.emb_ssubst] at h₁ h₂ ⊢
    exact .stoupBetaLab h₁ h₂
  | fix_beta s t =>
    simp only [LTm.emb, LTm.emb_ssubst] at h₁ h₂ ⊢
    exact .fixBeta h₁ h₂
  | fix_nat s u t =>
    simp only [LTm.emb, LTm.emb_ssubst] at h₁ h₂ ⊢
    exact .fixNat h₁ h₂
  | fix_diag s t =>
    simp only [LTm.emb, LTm.emb_ssubst] at h₁ h₂ ⊢
    exact .fixDiag h₁ h₂

theorem _root_.SSA.VEqv.proof_val_eq (I : Model 𝔸 S W) {Γ : Ctx S} {A : S.Ty} {v v' : Tm S .pure Γ A}
    (h : VEqv v v') : ∀ γ : I.env Γ, I.val v γ = I.val v' γ := by
  induction h with
  | refl v => exact fun _ => rfl
  | symm _ ih => exact fun γ => (ih γ).symm
  | trans _ _ ih₁ ih₂ => exact fun γ => (ih₁ γ).trans (ih₂ γ)
  | pop_congr p _ ih =>
    intro γ
    simp only [Model.val]
    rw [ih γ]
  | let_congr _ _ ih₁ ih₂ =>
    intro γ
    simp only [Model.val]
    rw [ih₁ γ, ih₂]
  | pair_congr _ _ ih₁ ih₂ =>
    intro γ
    simp only [Model.val]
    rw [ih₁ γ, ih₂ γ]
  | letpair_congr _ _ ih₁ ih₂ =>
    intro γ
    simp only [Model.val]
    rw [ih₁ γ, ih₂]
  | inl_congr _ ih =>
    intro γ
    simp only [Model.val]
    rw [ih γ]
  | inr_congr _ ih =>
    intro γ
    simp only [Model.val]
    rw [ih γ]
  | case_congr _ _ _ ih ih₁ ih₂ =>
    intro γ
    simp only [Model.val]
    rw [ih γ]
    cases I.val _ γ with
    | inl a => exact ih₁ (γ, a)
    | inr b => exact ih₂ (γ, b)
  | abort_congr _ ih =>
    intro γ
    simp only [Model.val]
    rw [ih γ]
  | let_beta v e =>
    intro γ
    simp only [Model.val]
    rw [I.val_subst, I.substEnv_cons, I.substEnv_id]
  | pair_beta v w e =>
    intro γ
    simp only [Model.val]
    rw [I.val_subst, I.substEnv_cons, I.substEnv_cons, I.substEnv_id]
  | pair_eta v e =>
    intro γ
    simp only [Model.val]
    rw [I.val_subst, I.val_subst, I.substEnv_cons, I.substEnv_id]
    unfold Subst.pair
    rw [I.substEnv_cons, I.substEnv_wk₂]
    simp only [Model.val]
    rfl
  | case_beta_l v e e' =>
    intro γ
    simp only [Model.val]
    rw [I.val_subst, I.substEnv_cons, I.substEnv_id]
  | case_beta_r v e e' =>
    intro γ
    simp only [Model.val]
    rw [I.val_subst, I.substEnv_cons, I.substEnv_id]
  | case_eta v e =>
    intro γ
    simp only [Model.val]
    rw [I.val_subst, I.substEnv_cons, I.substEnv_id]
    cases I.val v γ with
    | inl a =>
      show I.val (e.subst (Subst.wk.cons (.inl (.var .z)))) (γ, a) = _
      rw [I.val_subst, I.substEnv_cons, I.substEnv_wk]
      simp only [Model.val]
      rfl
    | inr b =>
      show I.val (e.subst (Subst.wk.cons (.inr (.var .z)))) (γ, b) = _
      rw [I.val_subst, I.substEnv_cons, I.substEnv_wk]
      simp only [Model.val]
      rfl
  | zero_eta v e => exact fun γ => (I.val v γ).elim
  | unit_eta v => exact fun _ => rfl

theorem _root_.SSA.VEqv.proof_cder_subst₁ {A : S.Ty} {v w : Tm S .pure Γ A} (h : VEqv v w)
    (c : LTm S (A :: Γ) l .reg) {b : Bool} {L : LTyR T.parts Γ l} {P : CAssn T Γ} {ε ε' : 𝓔.E Γ}
    (h₁ : CDer Sg 𝓔 Ax (.reg .part L ((c.subst₁ v).emb T) P ε))
    (h₂ : CDer Sg 𝓔 Ax (.reg .part L ((c.subst₁ w).emb T) P ε')) :
    CDer Sg 𝓔 Ax (.eqReg b L ((c.subst₁ v).emb T) ((c.subst₁ w).emb T) P) := by
  simp only [LTm.emb_subst] at h₁ h₂ ⊢
  exact .rewrite (c.emb T) (fun γ _ => h.proof_val_eq I γ) h₁ h₂

theorem _root_.SSA.VEqv.proof_cder_app {A : S.Ty} {v w : Tm S .pure Γ A} (h : VEqv v w)
    (t : Lbl S Γ l (.arr A)) {b : Bool} {L : LTyR T.parts Γ l} {P : CAssn T Γ} {ε ε' : 𝓔.E Γ}
    (h₁ : CDer Sg 𝓔 Ax (.reg .part L ((LTm.app t v).emb T) P ε))
    (h₂ : CDer Sg 𝓔 Ax (.reg .part L ((LTm.app t w).emb T) P ε')) :
    CDer Sg 𝓔 Ax (.eqReg b L ((LTm.app t v).emb T) ((LTm.app t w).emb T) P) := by
  have e : ∀ u : Tm S .pure Γ A, (LTm.app t.wk (.var .z)).subst₁ u = LTm.app t u := fun u => by
    show LTm.app (t.wk.subst₁ u) _ = _
    rw [LTm.subst₁_wk]
    simp only [Tm.subst, Tm.up_pure]
    rfl
  rw [← e v] at h₁
  rw [← e w] at h₂
  rw [← e v, ← e w]
  exact h.proof_cder_subst₁ _ h₁ h₂

end Ref

end SSA
