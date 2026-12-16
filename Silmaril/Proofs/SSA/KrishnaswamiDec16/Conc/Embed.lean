module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.Embed.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/Embed.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.ModelD16 𝔸 S W}

open Ref

namespace LTm

variable {T : ThrModelD16 I} {Γ Δ : Ctx S} {L L₀ : S.LTy} {P : S.CTy}

theorem Pure.proof_embD16 {u : LTm S Γ L P} (h : u.Pure) : (u.embD16 T).Pure := by
  induction h with
  | stoup => exact .stoup
  | fst _ ih => exact .fst ih
  | snd _ ih => exact .snd ih
  | pair _ _ ih ih' => exact .pair ih ih'
  | top => exact .top
  | lam _ ih => exact .lam ih
  | app v _ ih => exact .app v ih
  | let_ v _ ih => exact .let_ v ih
  | letpair v _ ih => exact .letpair v ih
  | case v _ _ ih ih' => exact .case v ih ih'
  | abort v => exact .abort v
  | slet _ _ ih ih' => exact .slet ih ih'

end LTm

namespace Ref

variable {T : ThrModelD16 I} {𝓔 : CEffAlgD16 T} {Sg : SpecsD16 I} {Ax : CAxD16 T} {Γ : Ctx S} {l : S.LTy}

theorem _root_.SSA.LAx.proof_cder_regD16 {r r' : LTm S Γ l .reg} (h : LAx r r') {b : Bool}
    {L : LTyRD16 T.parts Γ l} {P : CAssnD16 T Γ} {ε ε' : 𝓔.E Γ}
    (h₁ : CDerD16 Sg 𝓔 Ax (.reg .part L (r.embD16 T) P ε))
    (h₂ : CDerD16 Sg 𝓔 Ax (.reg .part L (r'.embD16 T) P ε')) :
    CDerD16 Sg 𝓔 Ax (.eqReg b L (r.embD16 T) (r'.embD16 T) P) := by
  cases h with
  | arr_beta r v =>
    simp only [LTm.embD16, LTm.emb_substD16] at h₁ h₂ ⊢
    exact .arrBeta h₁ h₂
  | letpair_beta v w r =>
    simp only [LTm.embD16, LTm.emb_substD16] at h₁ h₂ ⊢
    exact .prodBeta h₁ h₂
  | letpair_eta v r =>
    simp only [LTm.embD16, LTm.emb_substD16] at h₁ h₂ ⊢
    exact .prodEta h₁ h₂
  | case_beta_l v r₁ r₂ =>
    simp only [LTm.embD16, LTm.emb_substD16] at h₁ h₂ ⊢
    exact .sumBetaL h₁ h₂
  | case_beta_r v r₁ r₂ =>
    simp only [LTm.embD16, LTm.emb_substD16] at h₁ h₂ ⊢
    exact .sumBetaR h₁ h₂
  | case_eta v r =>
    simp only [LTm.embD16, LTm.emb_substD16] at h₁ h₂ ⊢
    exact .sumEta h₁ h₂
  | zero_eta v r => exact .zeroEta v h₁ h₂
  | let_beta v r =>
    simp only [LTm.embD16, LTm.emb_substD16] at h₁ h₂ ⊢
    exact .letBeta h₁ h₂
  | slet_beta t u =>
    simp only [LTm.embD16, LTm.emb_ssubstD16] at h₁ h₂ ⊢
    exact .stoupBetaReg h₁ h₂

theorem _root_.SSA.LAx.proof_cder_labD16 {k : S.LTy} {t t' : LTm S Γ l (.lab k)} (h : LAx t t') {b : Bool}
    {L : LTyRD16 T.parts Γ l} {M : LTyRD16 T.parts Γ k}
    (h₁ : CDerD16 Sg 𝓔 Ax (.lab .part L (t.embD16 T) M))
    (h₂ : CDerD16 Sg 𝓔 Ax (.lab .part L (t'.embD16 T) M)) :
    CDerD16 Sg 𝓔 Ax (.eqLab b L (t.embD16 T) (t'.embD16 T) M) := by
  cases h with
  | arr_eta t =>
    simp only [LTm.embD16, LTm.emb_renD16] at h₁ h₂ ⊢
    exact .arrEta h₁ h₂
  | fst_pair t s => exact .andBeta1 h₁ h₂
  | snd_pair t s => exact .andBeta2 h₁ h₂
  | pair_eta t => exact .andEta h₁ h₂
  | top_eta t => exact .topEta h₁ h₂
  | slet_beta t u =>
    simp only [LTm.embD16, LTm.emb_ssubstD16] at h₁ h₂ ⊢
    exact .stoupBetaLab h₁ h₂
  | fix_beta s t =>
    simp only [LTm.embD16, LTm.emb_ssubstD16] at h₁ h₂ ⊢
    exact .fixBeta h₁ h₂
  | fix_nat s u t =>
    simp only [LTm.embD16, LTm.emb_ssubstD16] at h₁ h₂ ⊢
    exact .fixNat h₁ h₂
  | fix_diag s t =>
    simp only [LTm.embD16, LTm.emb_ssubstD16] at h₁ h₂ ⊢
    exact .fixDiag h₁ h₂

theorem _root_.SSA.VEqv.proof_val_eqD16 (I : ModelD16 𝔸 S W) {Γ : Ctx S} {A : S.Ty} {v v' : Tm S .pure Γ A}
    (h : VEqv v v') : ∀ γ : I.env Γ, I.val v γ = I.val v' γ := by
  induction h with
  | refl v => exact fun _ => rfl
  | symm _ ih => exact fun γ => (ih γ).symm
  | trans _ _ ih₁ ih₂ => exact fun γ => (ih₁ γ).trans (ih₂ γ)
  | pop_congr p _ ih =>
    intro γ
    simp only [ModelD16.val]
    rw [ih γ]
  | let_congr _ _ ih₁ ih₂ =>
    intro γ
    simp only [ModelD16.val]
    rw [ih₁ γ, ih₂]
  | pair_congr _ _ ih₁ ih₂ =>
    intro γ
    simp only [ModelD16.val]
    rw [ih₁ γ, ih₂ γ]
  | letpair_congr _ _ ih₁ ih₂ =>
    intro γ
    simp only [ModelD16.val]
    rw [ih₁ γ, ih₂]
  | inl_congr _ ih =>
    intro γ
    simp only [ModelD16.val]
    rw [ih γ]
  | inr_congr _ ih =>
    intro γ
    simp only [ModelD16.val]
    rw [ih γ]
  | case_congr _ _ _ ih ih₁ ih₂ =>
    intro γ
    simp only [ModelD16.val]
    rw [ih γ]
    cases I.val _ γ with
    | inl a => exact ih₁ (γ, a)
    | inr b => exact ih₂ (γ, b)
  | abort_congr _ ih =>
    intro γ
    simp only [ModelD16.val]
    rw [ih γ]
  | let_beta v e =>
    intro γ
    simp only [ModelD16.val]
    rw [I.val_subst, I.substEnv_cons, I.substEnv_id]
  | pair_beta v w e =>
    intro γ
    simp only [ModelD16.val]
    rw [I.val_subst, I.substEnv_cons, I.substEnv_cons, I.substEnv_id]
  | pair_eta v e =>
    intro γ
    simp only [ModelD16.val]
    rw [I.val_subst, I.val_subst, I.substEnv_cons, I.substEnv_id]
    unfold Subst.pair
    rw [I.substEnv_cons, I.substEnv_wk₂]
    simp only [ModelD16.val]
    rfl
  | case_beta_l v e e' =>
    intro γ
    simp only [ModelD16.val]
    rw [I.val_subst, I.substEnv_cons, I.substEnv_id]
  | case_beta_r v e e' =>
    intro γ
    simp only [ModelD16.val]
    rw [I.val_subst, I.substEnv_cons, I.substEnv_id]
  | case_eta v e =>
    intro γ
    simp only [ModelD16.val]
    rw [I.val_subst, I.substEnv_cons, I.substEnv_id]
    cases I.val v γ with
    | inl a =>
      show I.val (e.subst (Subst.wk.cons (.inl (.var .z)))) (γ, a) = _
      rw [I.val_subst, I.substEnv_cons, I.substEnv_wk]
      simp only [ModelD16.val]
      rfl
    | inr b =>
      show I.val (e.subst (Subst.wk.cons (.inr (.var .z)))) (γ, b) = _
      rw [I.val_subst, I.substEnv_cons, I.substEnv_wk]
      simp only [ModelD16.val]
      rfl
  | zero_eta v e => exact fun γ => (I.val v γ).elim
  | unit_eta v => exact fun _ => rfl

theorem _root_.SSA.VEqv.proof_cder_subst₁D16 {A : S.Ty} {v w : Tm S .pure Γ A} (h : VEqv v w)
    (c : LTm S (A :: Γ) l .reg) {b : Bool} {L : LTyRD16 T.parts Γ l} {P : CAssnD16 T Γ} {ε ε' : 𝓔.E Γ}
    (h₁ : CDerD16 Sg 𝓔 Ax (.reg .part L ((c.subst₁ v).embD16 T) P ε))
    (h₂ : CDerD16 Sg 𝓔 Ax (.reg .part L ((c.subst₁ w).embD16 T) P ε')) :
    CDerD16 Sg 𝓔 Ax (.eqReg b L ((c.subst₁ v).embD16 T) ((c.subst₁ w).embD16 T) P) := by
  simp only [LTm.emb_substD16] at h₁ h₂ ⊢
  exact .rewrite (c.embD16 T) (fun γ _ => h.proof_val_eqD16 I γ) h₁ h₂

theorem _root_.SSA.VEqv.proof_cder_appD16 {A : S.Ty} {v w : Tm S .pure Γ A} (h : VEqv v w)
    (t : Lbl S Γ l (.arr A)) {b : Bool} {L : LTyRD16 T.parts Γ l} {P : CAssnD16 T Γ} {ε ε' : 𝓔.E Γ}
    (h₁ : CDerD16 Sg 𝓔 Ax (.reg .part L ((LTm.app t v).embD16 T) P ε))
    (h₂ : CDerD16 Sg 𝓔 Ax (.reg .part L ((LTm.app t w).embD16 T) P ε')) :
    CDerD16 Sg 𝓔 Ax (.eqReg b L ((LTm.app t v).embD16 T) ((LTm.app t w).embD16 T) P) := by
  have e : ∀ u : Tm S .pure Γ A, (LTm.app t.wk (.var .z)).subst₁ u = LTm.app t u := fun u => by
    show LTm.app (t.wk.subst₁ u) _ = _
    rw [LTm.subst₁_wk]
    simp only [Tm.subst, Tm.up_pure]
    rfl
  rw [← e v] at h₁
  rw [← e w] at h₂
  rw [← e v, ← e w]
  exact h.proof_cder_subst₁D16 _ h₁ h₂

end Ref

end SSA
