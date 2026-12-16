module

public import Silmaril.SSA.KrishnaswamiStageOps.Conc.Embed.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.Conc.Rules.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/Embed.lean
   Revision aec6fb553e800aebde68380dab7b86ef6da49fba. See docs/ssa/ssa-v2/krishnaswami-run-order.md. -/

public section

namespace SSA.RunOrder

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Specified.Ref (OpSpecs)

open Nom SepAlg

open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Designated.Ref.Interpretation 𝔸 𝒟 W}

open _root_.SSA.RunOrder.Ref

namespace Ref

variable {T : ThrModel I 𝒩} {𝓔 : CEffAlg T} {Sg : OpSpecs T} {Ax : CAx T} {Γ : Ctx S} {ξ : Comp Γ}
  {l : S.LTy}

theorem _root_.SSA.RunOrder.LAx.proof_cder_reg {r r' : LTm S Γ l .reg} (h : LAx r r') {b : Bool}
    {L : LTyR T.parts Γ l} {P : CAssn T Γ} {ε ε' : 𝓔.E Γ}
    (h₁ : CDer Sg 𝓔 Ax (.reg .part L (Designated.LTm.emb T r) P ε))
    (h₂ : CDer Sg 𝓔 Ax (.reg .part L (Designated.LTm.emb T r') P ε')) :
    CDer Sg 𝓔 Ax (.eqReg b L (Designated.LTm.emb T r) (Designated.LTm.emb T r') P) := by
  cases h with
  | arr_beta r v =>
    simp only [Designated.LTm.emb, Designated.LTm.emb_subst₁] at h₁ h₂ ⊢
    exact .arrBeta h₁ h₂
  | letpair_beta v w r =>
    simp only [Designated.LTm.emb, Designated.LTm.emb_subst₂] at h₁ h₂ ⊢
    exact .prodBeta h₁ h₂
  | letpair_eta v r =>
    simp only [Designated.LTm.emb, Designated.LTm.emb_subst₁,
      Designated.LTm.emb_subst_pair] at h₁ h₂ ⊢
    exact .prodEta h₁ h₂
  | case_beta_l v r₁ r₂ =>
    simp only [Designated.LTm.emb, Designated.LTm.emb_subst₁] at h₁ h₂ ⊢
    exact .sumBetaL h₁ h₂
  | case_beta_r v r₁ r₂ =>
    simp only [Designated.LTm.emb, Designated.LTm.emb_subst₁] at h₁ h₂ ⊢
    exact .sumBetaR h₁ h₂
  | case_eta v r =>
    simp only [Designated.LTm.emb, Designated.LTm.emb_subst₁, Designated.LTm.emb_substTop] at h₁ h₂ ⊢
    exact .sumEta h₁ h₂
  | zero_eta v r => exact .zeroEta v h₁ h₂
  | let_beta v r =>
    simp only [Designated.LTm.emb, Designated.LTm.emb_subst₁] at h₁ h₂ ⊢
    exact .letBeta h₁ h₂
  | slet_beta t u =>
    simp only [Designated.LTm.emb, Designated.LTm.emb_ssubst] at h₁ h₂ ⊢
    exact .stoupBetaReg h₁ h₂

theorem _root_.SSA.RunOrder.LAx.proof_cder_lab {k : S.LTy} {t t' : LTm S Γ l (.lab k)} (h : LAx t t') {b : Bool}
    {L : LTyR T.parts Γ l} {M : LTyR T.parts Γ k}
    (h₁ : CDer Sg 𝓔 Ax (.lab .part L (Designated.LTm.emb T t) M))
    (h₂ : CDer Sg 𝓔 Ax (.lab .part L (Designated.LTm.emb T t') M)) :
    CDer Sg 𝓔 Ax (.eqLab b L (Designated.LTm.emb T t) (Designated.LTm.emb T t') M) := by
  cases h with
  | arr_eta t =>
    simp only [Designated.LTm.emb, Designated.LTm.emb_wk] at h₁ h₂ ⊢
    exact .arrEta h₁ h₂
  | fst_pair t s => exact .andBeta1 h₁ h₂
  | snd_pair t s => exact .andBeta2 h₁ h₂
  | pair_eta t => exact .andEta h₁ h₂
  | top_eta t => exact .topEta h₁ h₂
  | slet_beta t u =>
    simp only [Designated.LTm.emb, Designated.LTm.emb_ssubst] at h₁ h₂ ⊢
    exact .stoupBetaLab h₁ h₂
  | fix_beta s t =>
    simp only [Designated.LTm.emb, Designated.LTm.emb_ssubst] at h₁ h₂ ⊢
    exact .fixBeta h₁ h₂
  | fix_nat s u t =>
    simp only [Designated.LTm.emb, Designated.LTm.emb_ssubst] at h₁ h₂ ⊢
    exact .fixNat h₁ h₂
  | fix_diag s t =>
    simp only [Designated.LTm.emb, Designated.LTm.emb_ssubst] at h₁ h₂ ⊢
    exact .fixDiag h₁ h₂

theorem _root_.SSA.RunOrder.VEqv.proof_cder_subst₁ {A : S.Ty} {v w : Tm S .pure Γ A} (h : VEqv v w)
    (c : LTm S (A :: Γ) l .reg) {b : Bool} {L : LTyR T.parts Γ l} {P : CAssn T Γ} {ε ε' : 𝓔.E Γ}
    (h₁ : CDer Sg 𝓔 Ax (.reg .part L (Designated.LTm.emb T (c.subst₁ v)) P ε))
    (h₂ : CDer Sg 𝓔 Ax (.reg .part L (Designated.LTm.emb T (c.subst₁ w)) P ε')) :
    CDer Sg 𝓔 Ax (.eqReg b L (Designated.LTm.emb T (c.subst₁ v)) (Designated.LTm.emb T (c.subst₁ w)) P) := by
  simp only [Designated.LTm.emb_subst₁] at h₁ h₂ ⊢
  refine .rewrite (Designated.LTm.emb T c) (fun γ _ => ?_) h₁ h₂
  rw [Tm.lg_ofAll, Tm.lg_ofAll]
  exact Designated.VEqv.val_eq I h γ

theorem _root_.SSA.RunOrder.VEqv.proof_cder_app {A : S.Ty} {v w : Tm S .pure Γ A} (h : VEqv v w)
    (t : Lbl S Γ l (.arr A)) {b : Bool} {L : LTyR T.parts Γ l} {P : CAssn T Γ} {ε ε' : 𝓔.E Γ}
    (h₁ : CDer Sg 𝓔 Ax (.reg .part L (Designated.LTm.emb T (LTm.app t v)) P ε))
    (h₂ : CDer Sg 𝓔 Ax (.reg .part L (Designated.LTm.emb T (LTm.app t w)) P ε')) :
    CDer Sg 𝓔 Ax (.eqReg b L (Designated.LTm.emb T (LTm.app t v)) (Designated.LTm.emb T (LTm.app t w)) P) := by
  have e : ∀ u : Tm S .pure Γ A, (LTm.app t.wk (.var .z)).subst₁ u = LTm.app t u := fun u => by
    show LTm.app (t.wk.subst₁ u) _ = _
    rw [LTm.subst₁_wk]
    simp only [Tm.subst, Tm.up_pure]
    rfl
  rw [← e v] at h₁
  rw [← e w] at h₂
  rw [← e v, ← e w]
  exact RunOrder.VEqv.proof_cder_subst₁ h _ h₁ h₂

end Ref

end SSA.RunOrder
