module

public import Silmaril.SSA.Krishnaswami9BA.Conc.Embed.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/Embed.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.ModelD16 𝔸 S W}

open Ref

namespace LTm

variable {T : ThrModelD16 I} {Γ Δ : Ctx S} {ξ : Comp Γ} {ζ : Comp Δ} {L L₀ : S.LTy} {P : S.CTy}

theorem Pure.proof_emb9BA {u : LTm S Γ L P} (h : u.Pure) : (u.emb9BA T).Pure := by
  induction h with
  | stoup => exact .stoup
  | fst _ ih => exact .fst ih
  | snd _ ih => exact .snd ih
  | pair _ _ ih ih' => exact .pair ih ih'
  | top => exact .top
  | lam _ ih => exact .lam ih
  | app v _ ih => exact .app _ ih
  | let_ v _ ih => exact .let_ _ ih
  | letpair v _ ih => exact .letpair _ ih
  | case v _ _ ih ih' => exact .case _ ih ih'
  | abort v => exact .abort _
  | slet _ _ ih ih' => exact .slet ih ih'

end LTm

namespace Ref

variable {T : ThrModelD16 I}

variable {Γ Δ : Ctx S} {ξ : Comp Γ} {ζ : Comp Δ} {l : S.LTy} {P : S.CTy}

theorem CTm9BA.proof_erase_ren (t : CTm9BA T Γ ξ l P) (ρ : MRen ξ ζ) :
    (t.ren ρ).erase = t.erase.map (LTm.ren ρ.val) := by
  induction t generalizing Δ with
  | stoup => rfl
  | top => rfl
  | abort v => rfl
  | observe A Q r ih => exact ih ρ.liftG
  | fork _ _ _ _ => rfl
  | join _ _ => rfl
  | detach _ _ => rfl
  | newlock _ _ => rfl
  | acquire _ _ => rfl
  | release _ _ => rfl
  | destroy _ _ => rfl
  | pair t s iht ihs =>
    simp only [CTm9BA.ren, CTm9BA.erase, iht, ihs]
    cases t.erase <;> cases s.erase <;> rfl
  | fix s t ihs iht =>
    simp only [CTm9BA.ren, CTm9BA.erase, iht, ihs]
    cases t.erase <;> cases s.erase <;> rfl
  | case v r₁ r₂ ih₁ ih₂ =>
    simp only [CTm9BA.ren, CTm9BA.erase, ih₁, ih₂]
    cases r₁.erase <;> cases r₂.erase <;> rfl
  | slet t u iht ihu =>
    simp only [CTm9BA.ren, CTm9BA.erase, iht, ihu]
    cases t.erase <;> cases u.erase <;> rfl
  | _ => simp_all [CTm9BA.ren, CTm9BA.erase, LTm.ren, Option.map_map, Function.comp_def]

end Ref

namespace Ref

variable {T : ThrModelD16 I} {𝓔 : CEffAlg9BA T} {Sg : SpecsD16 I} {Ax : CAx9BA T} {Γ : Ctx S} {ξ : Comp Γ}
  {l : S.LTy}

theorem _root_.SSA.LAx.proof_cder_reg9BA {r r' : LTm S Γ l .reg} (h : LAx r r') {b : Bool}
    {L : LTyRD16 T.parts Γ l} {P : CAssnD16 T Γ} {ε ε' : 𝓔.E Γ}
    (h₁ : CDer9BA Sg 𝓔 Ax (.reg .part L (r.emb9BA T) P ε))
    (h₂ : CDer9BA Sg 𝓔 Ax (.reg .part L (r'.emb9BA T) P ε')) :
    CDer9BA Sg 𝓔 Ax (.eqReg b L (r.emb9BA T) (r'.emb9BA T) P) := by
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

theorem _root_.SSA.LAx.proof_cder_lab9BA {k : S.LTy} {t t' : LTm S Γ l (.lab k)} (h : LAx t t') {b : Bool}
    {L : LTyRD16 T.parts Γ l} {M : LTyRD16 T.parts Γ k}
    (h₁ : CDer9BA Sg 𝓔 Ax (.lab .part L (t.emb9BA T) M))
    (h₂ : CDer9BA Sg 𝓔 Ax (.lab .part L (t'.emb9BA T) M)) :
    CDer9BA Sg 𝓔 Ax (.eqLab b L (t.emb9BA T) (t'.emb9BA T) M) := by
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

theorem _root_.SSA.VEqv.proof_cder_subst₁9BA {A : S.Ty} {v w : Tm S .pure Γ A} (h : VEqv v w)
    (c : LTm S (A :: Γ) l .reg) {b : Bool} {L : LTyRD16 T.parts Γ l} {P : CAssnD16 T Γ} {ε ε' : 𝓔.E Γ}
    (h₁ : CDer9BA Sg 𝓔 Ax (.reg .part L ((c.subst₁ v).emb9BA T) P ε))
    (h₂ : CDer9BA Sg 𝓔 Ax (.reg .part L ((c.subst₁ w).emb9BA T) P ε')) :
    CDer9BA Sg 𝓔 Ax (.eqReg b L ((c.subst₁ v).emb9BA T) ((c.subst₁ w).emb9BA T) P) := by
  simp only [LTm.emb_subst₁] at h₁ h₂ ⊢
  refine .rewrite (c.emb9BA T) (fun γ _ => ?_) h₁ h₂
  rw [Tm.lg_ofAll, Tm.lg_ofAll]
  exact h.val_eqD16 I γ

theorem _root_.SSA.VEqv.proof_cder_app9BA {A : S.Ty} {v w : Tm S .pure Γ A} (h : VEqv v w)
    (t : Lbl S Γ l (.arr A)) {b : Bool} {L : LTyRD16 T.parts Γ l} {P : CAssnD16 T Γ} {ε ε' : 𝓔.E Γ}
    (h₁ : CDer9BA Sg 𝓔 Ax (.reg .part L ((LTm.app t v).emb9BA T) P ε))
    (h₂ : CDer9BA Sg 𝓔 Ax (.reg .part L ((LTm.app t w).emb9BA T) P ε')) :
    CDer9BA Sg 𝓔 Ax (.eqReg b L ((LTm.app t v).emb9BA T) ((LTm.app t w).emb9BA T) P) := by
  have e : ∀ u : Tm S .pure Γ A, (LTm.app t.wk (.var .z)).subst₁ u = LTm.app t u := fun u => by
    show LTm.app (t.wk.subst₁ u) _ = _
    rw [LTm.subst₁_wk]
    simp only [Tm.subst, Tm.up_pure]
    rfl
  rw [← e v] at h₁
  rw [← e w] at h₂
  rw [← e v, ← e w]
  exact h.proof_cder_subst₁9BA _ h₁ h₂

end Ref

end SSA
