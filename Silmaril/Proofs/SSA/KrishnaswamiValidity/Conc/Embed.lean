module

public import Silmaril.SSA.Krishnaswami9BA.Conc.Embed.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Conc.Rules.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/Embed.lean
   Revision 6e048a653d77c3682827cb4f9676d39c2986063a. See docs/ssa/ssa-v2/krishnaswami-validity.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.ModelD16 𝔸 S W}

open Ref

namespace Ref

variable {T : ThrModelD16 I} {𝓔 : Graded.CEffAlg T} {Sg : SpecsD16 I} {Ax : CAx9BA T} {Γ : Ctx S} {ξ : Comp Γ}
  {l : S.LTy}

theorem _root_.SSA.LAx.proof_cder_regGraded {r r' : LTm S Γ l .reg} (h : LAx r r') {b : Bool}
    {L : LTyRD16 T.parts Γ l} {P : CAssnD16 T Γ} {ε ε' : 𝓔.E Γ}
    (h₁ : Graded.CDer Sg 𝓔 Ax (.reg .part L (r.emb9BA T) P ε))
    (h₂ : Graded.CDer Sg 𝓔 Ax (.reg .part L (r'.emb9BA T) P ε')) :
    Graded.CDer Sg 𝓔 Ax (.eqReg b L (r.emb9BA T) (r'.emb9BA T) P) := by
  cases h with
  | arr_beta r v =>
    simp only [LTm.emb9BA, LTm.emb_subst₁] at h₁ h₂ ⊢
    exact .arrBeta h₁ h₂
  | letpair_beta v w r =>
    simp only [LTm.emb9BA, LTm.emb_subst₂] at h₁ h₂ ⊢
    exact .prodBeta h₁ h₂
  | letpair_eta v r =>
    simp only [LTm.emb9BA, LTm.emb_subst₁,
      LTm.emb_subst_pair] at h₁ h₂ ⊢
    exact .prodEta h₁ h₂
  | case_beta_l v r₁ r₂ =>
    simp only [LTm.emb9BA, LTm.emb_subst₁] at h₁ h₂ ⊢
    exact .sumBetaL h₁ h₂
  | case_beta_r v r₁ r₂ =>
    simp only [LTm.emb9BA, LTm.emb_subst₁] at h₁ h₂ ⊢
    exact .sumBetaR h₁ h₂
  | case_eta v r =>
    simp only [LTm.emb9BA, LTm.emb_subst₁, LTm.emb_substTop] at h₁ h₂ ⊢
    exact .sumEta h₁ h₂
  | zero_eta v r => exact .zeroEta v h₁ h₂
  | let_beta v r =>
    simp only [LTm.emb9BA, LTm.emb_subst₁] at h₁ h₂ ⊢
    exact .letBeta h₁ h₂
  | slet_beta t u =>
    simp only [LTm.emb9BA, LTm.emb_ssubst9BA] at h₁ h₂ ⊢
    exact .stoupBetaReg h₁ h₂

theorem _root_.SSA.LAx.proof_cder_labGraded {k : S.LTy} {t t' : LTm S Γ l (.lab k)} (h : LAx t t') {b : Bool}
    {L : LTyRD16 T.parts Γ l} {M : LTyRD16 T.parts Γ k}
    (h₁ : Graded.CDer Sg 𝓔 Ax (.lab .part L (t.emb9BA T) M))
    (h₂ : Graded.CDer Sg 𝓔 Ax (.lab .part L (t'.emb9BA T) M)) :
    Graded.CDer Sg 𝓔 Ax (.eqLab b L (t.emb9BA T) (t'.emb9BA T) M) := by
  cases h with
  | arr_eta t =>
    simp only [LTm.emb9BA, LTm.emb_wk] at h₁ h₂ ⊢
    exact .arrEta h₁ h₂
  | fst_pair t s => exact .andBeta1 h₁ h₂
  | snd_pair t s => exact .andBeta2 h₁ h₂
  | pair_eta t => exact .andEta h₁ h₂
  | top_eta t => exact .topEta h₁ h₂
  | slet_beta t u =>
    simp only [LTm.emb9BA, LTm.emb_ssubst9BA] at h₁ h₂ ⊢
    exact .stoupBetaLab h₁ h₂
  | fix_beta s t =>
    simp only [LTm.emb9BA, LTm.emb_ssubst9BA] at h₁ h₂ ⊢
    exact .fixBeta h₁ h₂
  | fix_nat s u t =>
    simp only [LTm.emb9BA, LTm.emb_ssubst9BA] at h₁ h₂ ⊢
    exact .fixNat h₁ h₂
  | fix_diag s t =>
    simp only [LTm.emb9BA, LTm.emb_ssubst9BA] at h₁ h₂ ⊢
    exact .fixDiag h₁ h₂

theorem _root_.SSA.VEqv.proof_cder_subst₁Graded {A : S.Ty} {v w : Tm S .pure Γ A} (h : VEqv v w)
    (c : LTm S (A :: Γ) l .reg) {b : Bool} {L : LTyRD16 T.parts Γ l} {P : CAssnD16 T Γ} {ε ε' : 𝓔.E Γ}
    (h₁ : Graded.CDer Sg 𝓔 Ax (.reg .part L ((c.subst₁ v).emb9BA T) P ε))
    (h₂ : Graded.CDer Sg 𝓔 Ax (.reg .part L ((c.subst₁ w).emb9BA T) P ε')) :
    Graded.CDer Sg 𝓔 Ax (.eqReg b L ((c.subst₁ v).emb9BA T) ((c.subst₁ w).emb9BA T) P) := by
  simp only [LTm.emb_subst₁] at h₁ h₂ ⊢
  refine .rewrite (c.emb9BA T) (fun γ _ => ?_) h₁ h₂
  rw [Tm.lg_ofAll, Tm.lg_ofAll]
  exact h.val_eqD16 I γ

theorem _root_.SSA.VEqv.proof_cder_appGraded {A : S.Ty} {v w : Tm S .pure Γ A} (h : VEqv v w)
    (t : Lbl S Γ l (.arr A)) {b : Bool} {L : LTyRD16 T.parts Γ l} {P : CAssnD16 T Γ} {ε ε' : 𝓔.E Γ}
    (h₁ : Graded.CDer Sg 𝓔 Ax (.reg .part L ((LTm.app t v).emb9BA T) P ε))
    (h₂ : Graded.CDer Sg 𝓔 Ax (.reg .part L ((LTm.app t w).emb9BA T) P ε')) :
    Graded.CDer Sg 𝓔 Ax (.eqReg b L ((LTm.app t v).emb9BA T) ((LTm.app t w).emb9BA T) P) := by
  have e : ∀ u : Tm S .pure Γ A, (LTm.app t.wk (.var .z)).subst₁ u = LTm.app t u := fun u => by
    show LTm.app (t.wk.subst₁ u) _ = _
    rw [LTm.subst₁_wk]
    simp only [Tm.subst, Tm.up_pure]
    rfl
  rw [← e v] at h₁
  rw [← e w] at h₂
  rw [← e v, ← e w]
  exact h.proof_cder_subst₁Graded _ h₁ h₂

end Ref

end SSA
