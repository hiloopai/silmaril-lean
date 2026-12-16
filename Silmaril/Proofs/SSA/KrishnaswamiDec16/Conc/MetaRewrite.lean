module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.MetaRewrite.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaRewrite.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W}

section Congr

variable {Γ : Ctx S}

theorem AssnD16.proof_eqTop_congr {A : S.Ty} {v v' : Tm S .pure Γ A} (h : ∀ γ, I.val v γ = I.val v' γ) :
    AssnD16.eqTop (I := I) v = AssnD16.eqTop v' := by
  unfold AssnD16.eqTop
  congr 1
  funext γ
  rw [h]

theorem AssnD16.proof_pairTop_congr {A B : S.Ty} {v v' : Tm S .pure Γ (.prod A B)}
    (h : ∀ γ, I.val v γ = I.val v' γ) : AssnD16.pairTop (I := I) v = AssnD16.pairTop v' := by
  unfold AssnD16.pairTop
  congr 1
  funext γ
  rw [h]

theorem AssnD16.proof_inlTop_congr {A B : S.Ty} {v v' : Tm S .pure Γ (.sum A B)}
    (h : ∀ γ, I.val v γ = I.val v' γ) : AssnD16.inlTop (I := I) v = AssnD16.inlTop v' := by
  unfold AssnD16.inlTop
  congr 1
  funext γ
  rw [h]

theorem AssnD16.proof_inrTop_congr {A B : S.Ty} {v v' : Tm S .pure Γ (.sum A B)}
    (h : ∀ γ, I.val v γ = I.val v' γ) : AssnD16.inrTop (I := I) v = AssnD16.inrTop v' := by
  unfold AssnD16.inrTop
  congr 1
  funext γ
  rw [h]

theorem AssnD16.proof_subst_congr {A : S.Ty} (P : AssnD16 I (A :: Γ)) {v v' : Tm S .pure Γ A}
    (h : ∀ γ, I.val v γ = I.val v' γ) : P.subst v = P.subst v' :=
  AssnD16.ext fun γ => by
    show P.sat (γ, I.val v γ) = P.sat (γ, I.val v' γ)
    rw [h]

theorem SpecD16.proof_preAt_congr {f : S.EOp} (sp : SpecD16 I f) {v v' : Tm S .pure Γ (S.esrc f)}
    (e : Tm S .pure Γ sp.G) (h : ∀ γ, I.val v γ = I.val v' γ) : sp.preAt v e = sp.preAt v' e :=
  AssnD16.ext fun γ => by
    show sp.pre (I.val v γ) _ = sp.pre (I.val v' γ) _
    rw [h]

theorem SpecD16.proof_postAt_congr {f : S.EOp} (sp : SpecD16 I f) {v v' : Tm S .pure Γ (S.esrc f)}
    (e : Tm S .pure Γ sp.G) (h : ∀ γ, I.val v γ = I.val v' γ) :
    sp.postAt v e = sp.postAt v' e :=
  AssnD16.ext fun γ => by
    show sp.post (I.val v γ.1) _ _ = sp.post (I.val v' γ.1) _ _
    rw [h]

variable {T : ThrModelD16 I}

theorem ThrModelD16.proof_val_congr (T : ThrModelD16 I) {A : S.Ty} {v v' : Tm S .pure Γ A}
    (h : ∀ γ, I.val v γ = I.val v' γ) : ∀ γ, T.parts.val v γ = T.parts.val v' γ := fun γ => by
  rw [T.val_eq, T.val_eq]
  exact h γ

theorem proof_handle_congrD16 {v v' : Tm S .pure Γ (.base T.tid)} (Q : FmlInD16 T Γ)
    (h : ∀ γ, I.val v γ = I.val v' γ) : handleD16 v Q = handleD16 v' Q :=
  AssnD16.ext fun γ => by simp only [handleD16, h]

theorem proof_cellA_congrD16 (q : ℚ) (hq : 0 < q) (hq' : q ≤ 1) (s : Bool)
    {v v' : Tm S .pure Γ (.base T.lck)} (R : FmlInD16 T Γ) (h : ∀ γ, I.val v γ = I.val v' γ) :
    cellAD16 q hq hq' s v R = cellAD16 q hq hq' s v' R :=
  AssnD16.ext fun γ => by simp only [cellAD16, cellAtD16, h]

theorem proof_lockA_congrD16 (q : ℚ) (hq : 0 < q) (hq' : q ≤ 1) {v v' : Tm S .pure Γ (.base T.lck)}
    (R : FmlInD16 T Γ) (h : ∀ γ, I.val v γ = I.val v' γ) :
    lockAD16 q hq hq' v R = lockAD16 q hq hq' v' R := proof_cellA_congrD16 q hq hq' false R h

theorem proof_heldA_congrD16 (q : ℚ) (hq : 0 < q) (hq' : q ≤ 1) {v v' : Tm S .pure Γ (.base T.lck)}
    (R : FmlInD16 T Γ) (h : ∀ γ, I.val v γ = I.val v' γ) :
    heldAD16 q hq hq' v R = heldAD16 q hq hq' v' R := proof_cellA_congrD16 q hq hq' true R h

end Congr

variable {T : ThrModelD16 I}

variable {𝓔 : CEffAlgD16 T}

variable {Sg : SpecsD16 I} {Ax : CAxD16 T}

theorem CDerOnD16.proof_simOK {R : Bool → CRuleD16 → Prop} (hs : R false .subEffectReg)
    (hE : ¬ R false .eqEffectReg) (hE' : ¬ R false .eqEffectLab) {j : CJudgD16 T 𝓔}
    (h : CDerOnD16 Sg 𝓔 Ax R j) : j.SimOK Sg Ax R := by
  induction h with
  | stoup hc μ => intro t' h; cases h; exact .stoup hc μ
  | fst hc μ _ ih => intro t' h; cases h with | fst h => exact .fst hc μ (ih _ h)
  | snd hc μ _ ih => intro t' h; cases h with | snd h => exact .snd hc μ (ih _ h)
  | pair hc μ _ _ ih ih' =>
    intro t' h; cases h with | pair h h' => exact .pair hc μ (ih _ h) (ih' _ h')
  | top hc μ => intro t' h; cases h; exact .top hc μ
  | lam hc μ _ ih => intro t' h; cases h with | lam h => exact .lam hc μ (ih _ h)
  | fix hc _ _ ih ih' =>
    intro t' h; cases h with | fix h h' => exact .fix hc (ih _ h) (ih' _ h')
  | fixTotal hc ρ hρ hwf _ _ ih ih' =>
    intro t' h
    cases h with | fix h h' => exact .fixTotal hc ρ hρ hwf (ih _ h) (ih' _ (h'.wk _))
  | forgetLab hc _ ih => intro t' h; exact .forgetLab hc (ih _ h)
  | sletLab hc μ _ _ ih ih' =>
    intro t' h; cases h with | slet h h' => exact .sletLab hc μ (ih _ h) (ih' _ h')
  | subLab hc μ _ hM ih => intro t' h; exact .subLab hc μ (ih _ h) hM
  | narrowLab hc μ _ hL ih => intro t' h; exact .narrowLab hc μ (ih _ h) hL
  | meet hc μ _ _ ih ih' => intro t' h; exact .meet hc μ (ih _ h) (ih' _ h)
  | frameLab hc μ _ F ih => intro t' h; exact .frameLab hc μ (ih _ h) F
  | exLab hc μ _ ih => intro t' h; exact .exLab hc μ (ih _ (h.wk _))
  | app hc μ _ v hφ ih =>
    intro r' h
    cases h with
    | app h hv =>
      rw [AssnD16.proof_subst_congr _ (T.proof_val_congr hv)]
      exact .app hc μ (ih _ h) _ hφ
  | let_ hc μ _ ih =>
    intro r' h
    cases h with
    | let_ hv h =>
      have h₁ := ih _ h
      rw [AssnD16.proof_eqTop_congr (T.proof_val_congr hv)] at h₁
      exact .let_ hc μ h₁
  | letpair hc μ _ ih =>
    intro r' h
    cases h with
    | letpair hv h =>
      have h₁ := ih _ h
      rw [AssnD16.proof_pairTop_congr (T.proof_val_congr hv)] at h₁
      exact .letpair hc μ h₁
  | case hc μ _ _ ih ih' =>
    intro r' h
    cases h with
    | case hv h h' =>
      have h₁ := ih _ h
      have h₂ := ih' _ h'
      rw [AssnD16.proof_inlTop_congr (T.proof_val_congr hv)] at h₁
      rw [AssnD16.proof_inrTop_congr (T.proof_val_congr hv)] at h₂
      exact .case hc μ h₁ h₂
  | abort hc μ v => intro r' h; cases h; exact .abort hc μ _
  | sletReg hc μ _ _ ih ih' =>
    intro r' h; cases h with | slet h h' => exact .sletReg hc μ (ih _ h) (ih' _ h')
  | conseq hc μ _ hP ih => intro r' h; exact .conseq hc μ (ih _ h) hP
  | narrowReg hc μ _ hL ih => intro r' h; exact .narrowReg hc μ (ih _ h) hL
  | or hc μ _ _ ih ih' => intro r' h; exact .or hc μ (ih _ h) (ih' _ h)
  | bot hc μ => intro r' h; exact .bot hc μ
  | frameReg hc μ _ F ih => intro r' h; exact .frameReg hc μ (ih _ h) F
  | exReg hc μ _ ih => intro r' h; exact .exReg hc μ (ih _ (h.wk _))
  | forgetReg hc _ ih => intro r' h; exact .forgetReg hc (ih _ h)
  | op hc μ v e _ ih =>
    intro r' h
    cases h with
    | op _ hv h =>
      have h₁ := ih _ h
      rw [SpecD16.proof_postAt_congr _ e hv] at h₁
      rw [SpecD16.proof_preAt_congr _ e hv]
      exact .subEffectReg hs μ (.op hc μ _ e h₁)
        (𝓔.seq_mono (𝓔.act_congr _ _ _ _ fun γ _ => (hv γ).symm) (𝓔.le_refl _ _))
  | opFresh hc μ v e hf _ ih =>
    intro r' h
    cases h with
    | op _ hv h =>
      have h₁ := ih _ h
      rw [SpecD16.proof_postAt_congr _ e hv] at h₁
      rw [SpecD16.proof_preAt_congr _ e hv]
      exact .subEffectReg hs μ (.opFresh hc μ _ e hf h₁)
        (𝓔.seq_mono (𝓔.act_congr _ _ _ _ fun γ _ => (hv γ).symm) (𝓔.le_refl _ _))
  | observe hc μ e hf _ ih =>
    intro r' h
    cases h with
    | observe _ eQ h => subst eQ; exact .observe hc μ e hf (ih _ h)
  | fork hc hΦ hent hP _ _ ih ih' =>
    intro r' h
    cases h with
    | fork eP eQ h h' => subst eP; subst eQ; exact .fork hc hΦ hent hP (ih _ h) (ih' _ h')
  | forkTotal hc hΦ hent hP hH _ _ ih ih' =>
    intro r' h
    cases h with
    | fork eP eQ h h' =>
      subst eP; subst eQ; exact .forkTotal hc hΦ hent hP hH (ih _ h) (ih' _ h')
  | join hc _ ih =>
    intro r' h
    cases h with
    | join hv h =>
      rw [proof_handle_congrD16 _ hv]
      exact .subEffectReg hs .part (.join hc (ih _ h))
        (𝓔.seq_mono (𝓔.joinT_congr _ _ _ fun γ _ => (hv γ).symm) (𝓔.le_refl _ _))
  | joinTotal hc hb _ ih =>
    intro r' h
    cases h with
    | join hv h =>
      rw [proof_handle_congrD16 _ hv]
      exact .subEffectReg hs .tot (.joinTotal hc hb (ih _ h))
        (𝓔.seq_mono (𝓔.joinT_congr _ _ _ fun γ _ => (hv γ).symm) (𝓔.le_refl _ _))
  | detach hc μ he _ ih =>
    intro r' h
    cases h with
    | detach hv h =>
      rw [proof_handle_congrD16 _ hv]
      exact .subEffectReg hs μ (.detach hc μ he (ih _ h))
        (𝓔.seq_mono (𝓔.detach_congr _ _ _ fun γ _ => (hv γ).symm) (𝓔.le_refl _ _))
  | newlock hc μ hR hH _ ih =>
    intro r' h
    cases h with
    | newlock eR h => subst eR; exact .newlock hc μ hR hH (ih _ h)
  | acquire hc μ hb _ ih =>
    intro r' h
    cases h with
    | acquire hv h =>
      have h₁ := ih _ h
      rw [proof_heldA_congrD16 _ _ _ _ hv] at h₁
      rw [proof_lockA_congrD16 _ _ _ _ hv]
      exact .subEffectReg hs μ (.acquire hc μ hb h₁)
        (𝓔.seq_mono (𝓔.acquire_congr _ _ _ fun γ _ => (hv γ).symm) (𝓔.le_refl _ _))
  | acquire1 hc μ hb _ ih =>
    intro r' h
    cases h with
    | acquire hv h =>
      have h₁ := ih _ h
      rw [proof_heldA_congrD16 _ _ _ _ hv] at h₁
      rw [proof_lockA_congrD16 _ _ _ _ hv]
      exact .subEffectReg hs μ (.acquire1 hc μ hb h₁)
        (𝓔.seq_mono (𝓔.acquire1_congr _ _ _ fun γ _ => (hv γ).symm) (𝓔.le_refl _ _))
  | release hc μ hH _ ih =>
    intro r' h
    cases h with
    | release hv h =>
      have h₁ := ih _ h
      rw [proof_lockA_congrD16 _ _ _ _ hv] at h₁
      rw [proof_heldA_congrD16 _ _ _ _ hv]
      exact .subEffectReg hs μ (.release hc μ hH h₁)
        (𝓔.seq_mono (𝓔.release_congr _ _ _ fun γ _ => (hv γ).symm) (𝓔.le_refl _ _))
  | destroy hc μ _ ih =>
    intro r' h
    cases h with
    | destroy hv h =>
      rw [proof_lockA_congrD16 _ _ _ _ hv]
      exact .subEffectReg hs μ (.destroy hc μ (ih _ h))
        (𝓔.seq_mono (𝓔.destroy_congr _ _ _ fun γ _ => (hv γ).symm) (𝓔.le_refl _ _))
  | subEffectReg hc μ _ hle ih => intro r' h; exact .subEffectReg hc μ (ih _ h) hle
  | thenReg hc μ _ δ ih => intro r' h; exact .thenReg hc μ (ih _ h) δ
  | thenLab hc μ _ δ ih => intro t' h; exact .thenLab hc μ (ih _ h) δ
  | roInv hc μ _ hro F' F δ ih => intro r' h; exact .roInv hc μ (ih _ h) hro F' F δ
  | eqEffectReg hc => exact absurd hc hE
  | eqEffectLab hc => exact absurd hc hE'
  | _ => exact trivial

end Ref

end SSA
