module

public import Silmaril.SSA.Krishnaswami.Conc.Embed.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.Rules.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/Embed.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.Model 𝔸 S W}

open Ref

namespace LTm

variable {T : ThrModel I} {Γ Δ : Ctx S} {L L₀ : S.LTy} {P : S.CTy}

theorem Pure.proof_emb {u : LTm S Γ L P} (h : u.Pure) : (u.emb T).Pure := by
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

variable {T : ThrModel I} {𝓔 : CEffAlgRev T} {Sg : Specs I} {Ax : CAx T} {Γ : Ctx S} {l : S.LTy}

theorem _root_.SSA.LAx.proof_cder_regRev {r r' : LTm S Γ l .reg} (h : LAx r r') {b : Bool}
    {L : LTyR T.parts Γ l} {P : CAssn T Γ} {ε ε' : 𝓔.E Γ}
    (h₁ : CDerRev Sg 𝓔 Ax (.reg .part L (r.emb T) P ε))
    (h₂ : CDerRev Sg 𝓔 Ax (.reg .part L (r'.emb T) P ε')) :
    CDerRev Sg 𝓔 Ax (.eqReg b L (r.emb T) (r'.emb T) P) := by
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

theorem _root_.SSA.LAx.proof_cder_labRev {k : S.LTy} {t t' : LTm S Γ l (.lab k)} (h : LAx t t') {b : Bool}
    {L : LTyR T.parts Γ l} {M : LTyR T.parts Γ k}
    (h₁ : CDerRev Sg 𝓔 Ax (.lab .part L (t.emb T) M))
    (h₂ : CDerRev Sg 𝓔 Ax (.lab .part L (t'.emb T) M)) :
    CDerRev Sg 𝓔 Ax (.eqLab b L (t.emb T) (t'.emb T) M) := by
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

theorem _root_.SSA.VEqv.proof_cder_subst₁Rev {A : S.Ty} {v w : Tm S .pure Γ A} (h : VEqv v w)
    (c : LTm S (A :: Γ) l .reg) {b : Bool} {L : LTyR T.parts Γ l} {P : CAssn T Γ} {ε ε' : 𝓔.E Γ}
    (h₁ : CDerRev Sg 𝓔 Ax (.reg .part L ((c.subst₁ v).emb T) P ε))
    (h₂ : CDerRev Sg 𝓔 Ax (.reg .part L ((c.subst₁ w).emb T) P ε')) :
    CDerRev Sg 𝓔 Ax (.eqReg b L ((c.subst₁ v).emb T) ((c.subst₁ w).emb T) P) := by
  simp only [LTm.emb_subst] at h₁ h₂ ⊢
  exact .rewrite (c.emb T) (fun γ _ => h.val_eq I γ) h₁ h₂

theorem _root_.SSA.VEqv.proof_cder_appRev {A : S.Ty} {v w : Tm S .pure Γ A} (h : VEqv v w)
    (t : Lbl S Γ l (.arr A)) {b : Bool} {L : LTyR T.parts Γ l} {P : CAssn T Γ} {ε ε' : 𝓔.E Γ}
    (h₁ : CDerRev Sg 𝓔 Ax (.reg .part L ((LTm.app t v).emb T) P ε))
    (h₂ : CDerRev Sg 𝓔 Ax (.reg .part L ((LTm.app t w).emb T) P ε')) :
    CDerRev Sg 𝓔 Ax (.eqReg b L ((LTm.app t v).emb T) ((LTm.app t w).emb T) P) := by
  have e : ∀ u : Tm S .pure Γ A, (LTm.app t.wk (.var .z)).subst₁ u = LTm.app t u := fun u => by
    show LTm.app (t.wk.subst₁ u) _ = _
    rw [LTm.subst₁_wk]
    simp only [Tm.subst, Tm.up_pure]
    rfl
  rw [← e v] at h₁
  rw [← e w] at h₂
  rw [← e v, ← e w]
  exact h.proof_cder_subst₁Rev _ h₁ h₂

end Ref

end SSA
