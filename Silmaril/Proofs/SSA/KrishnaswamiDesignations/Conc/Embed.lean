module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.Embed.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/Embed.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

public section

namespace SSA.Designated

open _root_.SSA.Ref

open Nom SepAlg

open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Ref.Interpretation 𝔸 𝒟 W}

open Ref

namespace LTm

variable {T : ThrModel I 𝒩} {Γ Δ : Ctx S} {ξ : Comp Γ} {ζ : Comp Δ} {L L₀ : S.LTy} {P : S.CTy}

theorem Pure.proof_emb {u : LTm S Γ L P} (h : u.Pure) : (LTm.emb T u).Pure := by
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

variable {T : ThrModel I 𝒩}

variable {Γ Δ : Ctx S} {ξ : Comp Γ} {ζ : Comp Δ} {l : S.LTy} {P : S.CTy}

theorem CTm.proof_erase_ren (t : CTm T Γ ξ l P) (ρ : MRen ξ ζ) :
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
    simp only [CTm.ren, CTm.erase, iht, ihs]
    cases t.erase <;> cases s.erase <;> rfl
  | fix s t ihs iht =>
    simp only [CTm.ren, CTm.erase, iht, ihs]
    cases t.erase <;> cases s.erase <;> rfl
  | case v r₁ r₂ ih₁ ih₂ =>
    simp only [CTm.ren, CTm.erase, ih₁, ih₂]
    cases r₁.erase <;> cases r₂.erase <;> rfl
  | slet t u iht ihu =>
    simp only [CTm.ren, CTm.erase, iht, ihu]
    cases t.erase <;> cases u.erase <;> rfl
  | _ => simp_all [CTm.ren, CTm.erase, LTm.ren, Option.map_map, Function.comp_def]

end Ref

namespace Ref

variable {T : ThrModel I 𝒩} {𝓔 : CEffAlg T} {Sg : Specs I} {Ax : CAx T} {Γ : Ctx S} {ξ : Comp Γ}
  {l : S.LTy}

theorem _root_.SSA.Designated.LAx.proof_cder_reg {r r' : LTm S Γ l .reg} (h : LAx r r') {b : Bool}
    {L : LTyR T.parts Γ l} {P : CAssn T Γ} {ε ε' : 𝓔.E Γ}
    (h₁ : CDer Sg 𝓔 Ax (.reg .part L (LTm.emb T r) P ε))
    (h₂ : CDer Sg 𝓔 Ax (.reg .part L (LTm.emb T r') P ε')) :
    CDer Sg 𝓔 Ax (.eqReg b L (LTm.emb T r) (LTm.emb T r') P) := by
  cases h with
  | arr_beta r v =>
    simp only [LTm.emb, LTm.emb_subst₁] at h₁ h₂ ⊢
    exact .arrBeta h₁ h₂
  | letpair_beta v w r =>
    simp only [LTm.emb, LTm.emb_subst₂] at h₁ h₂ ⊢
    exact .prodBeta h₁ h₂
  | letpair_eta v r =>
    simp only [LTm.emb, LTm.emb_subst₁,
      LTm.emb_subst_pair] at h₁ h₂ ⊢
    exact .prodEta h₁ h₂
  | case_beta_l v r₁ r₂ =>
    simp only [LTm.emb, LTm.emb_subst₁] at h₁ h₂ ⊢
    exact .sumBetaL h₁ h₂
  | case_beta_r v r₁ r₂ =>
    simp only [LTm.emb, LTm.emb_subst₁] at h₁ h₂ ⊢
    exact .sumBetaR h₁ h₂
  | case_eta v r =>
    simp only [LTm.emb, LTm.emb_subst₁, LTm.emb_substTop] at h₁ h₂ ⊢
    exact .sumEta h₁ h₂
  | zero_eta v r => exact .zeroEta v h₁ h₂
  | let_beta v r =>
    simp only [LTm.emb, LTm.emb_subst₁] at h₁ h₂ ⊢
    exact .letBeta h₁ h₂
  | slet_beta t u =>
    simp only [LTm.emb, LTm.emb_ssubst] at h₁ h₂ ⊢
    exact .stoupBetaReg h₁ h₂

theorem _root_.SSA.Designated.LAx.proof_cder_lab {k : S.LTy} {t t' : LTm S Γ l (.lab k)} (h : LAx t t') {b : Bool}
    {L : LTyR T.parts Γ l} {M : LTyR T.parts Γ k}
    (h₁ : CDer Sg 𝓔 Ax (.lab .part L (LTm.emb T t) M))
    (h₂ : CDer Sg 𝓔 Ax (.lab .part L (LTm.emb T t') M)) :
    CDer Sg 𝓔 Ax (.eqLab b L (LTm.emb T t) (LTm.emb T t') M) := by
  cases h with
  | arr_eta t =>
    simp only [LTm.emb, LTm.emb_wk] at h₁ h₂ ⊢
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

theorem _root_.SSA.Designated.VEqv.proof_val_eq (I : Interpretation 𝔸 𝒟 W) {Γ : Ctx S} {A : S.Ty}
    {v v' : Tm S .pure Γ A}
    (h : VEqv v v') : ∀ γ : I.env Γ, I.val v γ = I.val v' γ := by
  induction h with
  | refl v => exact fun _ => rfl
  | symm _ ih => exact fun γ => (ih γ).symm
  | trans _ _ ih₁ ih₂ => exact fun γ => (ih₁ γ).trans (ih₂ γ)
  | pop_congr p _ ih =>
    intro γ
    simp only [Interpretation.val]
    rw [ih γ]
  | let_congr _ _ ih₁ ih₂ =>
    intro γ
    simp only [Interpretation.val]
    rw [ih₁ γ, ih₂]
  | pair_congr _ _ ih₁ ih₂ =>
    intro γ
    simp only [Interpretation.val]
    rw [ih₁ γ, ih₂ γ]
  | letpair_congr _ _ ih₁ ih₂ =>
    intro γ
    simp only [Interpretation.val]
    rw [ih₁ γ, ih₂]
  | inl_congr _ ih =>
    intro γ
    simp only [Interpretation.val]
    rw [ih γ]
  | inr_congr _ ih =>
    intro γ
    simp only [Interpretation.val]
    rw [ih γ]
  | case_congr _ _ _ ih ih₁ ih₂ =>
    intro γ
    simp only [Interpretation.val]
    rw [ih γ]
    cases I.val _ γ with
    | inl a => exact ih₁ (γ, a)
    | inr b => exact ih₂ (γ, b)
  | abort_congr _ ih =>
    intro γ
    simp only [Interpretation.val]
    rw [ih γ]
  | let_beta v e =>
    intro γ
    simp only [Interpretation.val]
    rw [I.val_subst, I.substEnv_cons, I.substEnv_id]
  | pair_beta v w e =>
    intro γ
    simp only [Interpretation.val]
    rw [I.val_subst, I.substEnv_cons, I.substEnv_cons, I.substEnv_id]
  | pair_eta v e =>
    intro γ
    simp only [Interpretation.val]
    rw [I.val_subst, I.val_subst, I.substEnv_cons, I.substEnv_id]
    unfold Subst.pair
    rw [I.substEnv_cons, I.substEnv_wk₂]
    simp only [Interpretation.val]
    rfl
  | case_beta_l v e e' =>
    intro γ
    simp only [Interpretation.val]
    rw [I.val_subst, I.substEnv_cons, I.substEnv_id]
  | case_beta_r v e e' =>
    intro γ
    simp only [Interpretation.val]
    rw [I.val_subst, I.substEnv_cons, I.substEnv_id]
  | case_eta v e =>
    intro γ
    simp only [Interpretation.val]
    rw [I.val_subst, I.substEnv_cons, I.substEnv_id]
    cases I.val v γ with
    | inl a =>
      show I.val (e.subst (Subst.wk.cons (.inl (.var .z)))) (γ, a) = _
      rw [I.val_subst, I.substEnv_cons, I.substEnv_wk]
      simp only [Interpretation.val]
      rfl
    | inr b =>
      show I.val (e.subst (Subst.wk.cons (.inr (.var .z)))) (γ, b) = _
      rw [I.val_subst, I.substEnv_cons, I.substEnv_wk]
      simp only [Interpretation.val]
      rfl
  | zero_eta v e => exact fun γ => (I.val v γ).elim
  | unit_eta v => exact fun _ => rfl

theorem _root_.SSA.Designated.VEqv.proof_cder_subst₁ {A : S.Ty} {v w : Tm S .pure Γ A} (h : VEqv v w)
    (c : LTm S (A :: Γ) l .reg) {b : Bool} {L : LTyR T.parts Γ l} {P : CAssn T Γ} {ε ε' : 𝓔.E Γ}
    (h₁ : CDer Sg 𝓔 Ax (.reg .part L (LTm.emb T (c.subst₁ v)) P ε))
    (h₂ : CDer Sg 𝓔 Ax (.reg .part L (LTm.emb T (c.subst₁ w)) P ε')) :
    CDer Sg 𝓔 Ax (.eqReg b L (LTm.emb T (c.subst₁ v)) (LTm.emb T (c.subst₁ w)) P) := by
  simp only [LTm.emb_subst₁] at h₁ h₂ ⊢
  refine .rewrite (LTm.emb T c) (fun γ _ => ?_) h₁ h₂
  rw [Tm.lg_ofAll, Tm.lg_ofAll]
  exact VEqv.proof_val_eq I h γ

theorem _root_.SSA.Designated.VEqv.proof_cder_app {A : S.Ty} {v w : Tm S .pure Γ A} (h : VEqv v w)
    (t : Lbl S Γ l (.arr A)) {b : Bool} {L : LTyR T.parts Γ l} {P : CAssn T Γ} {ε ε' : 𝓔.E Γ}
    (h₁ : CDer Sg 𝓔 Ax (.reg .part L (LTm.emb T (LTm.app t v)) P ε))
    (h₂ : CDer Sg 𝓔 Ax (.reg .part L (LTm.emb T (LTm.app t w)) P ε')) :
    CDer Sg 𝓔 Ax (.eqReg b L (LTm.emb T (LTm.app t v)) (LTm.emb T (LTm.app t w)) P) := by
  have e : ∀ u : Tm S .pure Γ A, (LTm.app t.wk (.var .z)).subst₁ u = LTm.app t u := fun u => by
    show LTm.app (t.wk.subst₁ u) _ = _
    rw [LTm.subst₁_wk]
    simp only [Tm.subst, Tm.up_pure]
    rfl
  rw [← e v] at h₁
  rw [← e w] at h₂
  rw [← e v, ← e w]
  exact VEqv.proof_cder_subst₁ h _ h₁ h₂

end Ref

end SSA.Designated
