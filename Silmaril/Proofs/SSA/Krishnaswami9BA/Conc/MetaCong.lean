module

public import Silmaril.SSA.Krishnaswami9BA.Conc.MetaCong.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaCong.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I}

section Cong

variable {Rel : CTmRel9BA T}

theorem CTm9BA.Cong.proof_subst (hsub : Rel.SubstClosed) {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {P : S.CTy}
    {u u' : CTm9BA T Γ ξ l P} (h : CTm9BA.Cong Rel u u') {Δ : Ctx S} {ζ : Comp Δ} (σ : MSubst ξ ζ) :
    CTm9BA.Cong Rel (u.subst σ) (u'.subst σ) := by
  induction h generalizing Δ with
  | base hr => exact .base (hsub _ _ _ _ _ _ _ _ σ hr)
  | fst _ ih => simp only [CTm9BA.subst]; exact .fst (ih σ)
  | snd _ ih => simp only [CTm9BA.subst]; exact .snd (ih σ)
  | pairL s _ ih => simp only [CTm9BA.subst]; exact .pairL _ (ih σ)
  | pairR t _ ih => simp only [CTm9BA.subst]; exact .pairR _ (ih σ)
  | lam _ ih => simp only [CTm9BA.subst]; exact .lam (ih _)
  | fixL t _ ih => simp only [CTm9BA.subst]; exact .fixL _ (ih σ)
  | fixR s _ ih => simp only [CTm9BA.subst]; exact .fixR _ (ih σ)
  | app v _ ih => simp only [CTm9BA.subst]; exact .app _ (ih σ)
  | let_ v _ ih => simp only [CTm9BA.subst]; exact .let_ _ (ih _)
  | op f v _ ih => simp only [CTm9BA.subst]; exact .op f _ (ih _)
  | letpair v _ ih => simp only [CTm9BA.subst]; exact .letpair _ (ih _)
  | caseL v r₂ _ ih => simp only [CTm9BA.subst]; exact .caseL _ _ (ih _)
  | caseR v r₁ _ ih => simp only [CTm9BA.subst]; exact .caseR _ _ (ih _)
  | sletL u _ ih => simp only [CTm9BA.subst]; exact .sletL _ (ih σ)
  | sletR t _ ih => simp only [CTm9BA.subst]; exact .sletR _ (ih σ)
  | observe A P _ ih => simp only [CTm9BA.subst]; exact .observe A _ (ih σ.liftG)

theorem CTm9BA.Cong.proof_wkG (hsub : Rel.SubstClosed) {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {P : S.CTy}
    {A : S.Ty} {u u' : CTm9BA T Γ ξ l P} (h : CTm9BA.Cong Rel u u') :
    CTm9BA.Cong Rel (u.wkG (A := A)) u'.wkG := by
  rw [CTm9BA.wkG_eq_subst, CTm9BA.wkG_eq_subst]
  exact h.proof_subst hsub _

end Cong

variable {𝓔 : CEffAlg9BA T}

namespace CEffAlg9BA

variable {Γ : Ctx S} {ξ : Comp Γ}

theorem proof_wkBound_of {A : S.Ty} (P : CAssnD16 T (A :: Γ)) {ε : 𝓔.E Γ} {ε' : 𝓔.E (A :: Γ)}
    (f : (𝓔.fx ε').le (𝓔.fx (𝓔.wk (A := A) ε))) :
    ∃ δ : 𝓔.E Γ, 𝓔.le P ε' (𝓔.wk δ) ∧ (𝓔.fx δ).le (𝓔.fx ε) := by
  obtain ⟨δ, hδ, fδ⟩ := 𝓔.wkBound P ε'
  exact ⟨δ, hδ, fδ.trans (f.trans (𝓔.fx_wk ε))⟩

theorem proof_fx_seq_right (g : 𝓔.E Γ) {δ ε : 𝓔.E Γ} (f : (𝓔.fx δ).le (𝓔.fx ε)) :
    (𝓔.fx (𝓔.seq g δ)).le (𝓔.fx (𝓔.seq g ε)) :=
  Fx.le_iff.2 fun π hπ =>
    have h := 𝓔.pred_seq π g ε (𝓔.has_fx.1 hπ)
    𝓔.has_fx.2 (𝓔.pred_seq_mk π g δ h.1 (𝓔.has_fx.1 (Fx.le_iff.1 f π (𝓔.has_fx.2 h.2))))

theorem proof_fx_seq_left {δ ε : 𝓔.E Γ} (f : (𝓔.fx δ).le (𝓔.fx ε)) (g : 𝓔.E Γ) :
    (𝓔.fx (𝓔.seq δ g)).le (𝓔.fx (𝓔.seq ε g)) :=
  Fx.le_iff.2 fun π hπ =>
    have h := 𝓔.pred_seq π ε g (𝓔.has_fx.1 hπ)
    𝓔.has_fx.2 (𝓔.pred_seq_mk π δ g (𝓔.has_fx.1 (Fx.le_iff.1 f π (𝓔.has_fx.2 h.1))) h.2)

theorem proof_fx_join_left {δ ε : 𝓔.E Γ} (f : (𝓔.fx δ).le (𝓔.fx ε)) (g : 𝓔.E Γ) :
    (𝓔.fx (𝓔.join δ g)).le (𝓔.fx (𝓔.join ε g)) :=
  Fx.le_iff.2 fun π hπ =>
    have h := 𝓔.pred_join π ε g (𝓔.has_fx.1 hπ)
    𝓔.has_fx.2 (𝓔.pred_join_mk π δ g (𝓔.has_fx.1 (Fx.le_iff.1 f π (𝓔.has_fx.2 h.1))) h.2)

theorem proof_fx_join_right (g : 𝓔.E Γ) {δ ε : 𝓔.E Γ} (f : (𝓔.fx δ).le (𝓔.fx ε)) :
    (𝓔.fx (𝓔.join g δ)).le (𝓔.fx (𝓔.join g ε)) :=
  Fx.le_iff.2 fun π hπ =>
    have h := 𝓔.pred_join π g ε (𝓔.has_fx.1 hπ)
    𝓔.has_fx.2 (𝓔.pred_join_mk π g δ h.1 (𝓔.has_fx.1 (Fx.le_iff.1 f π (𝓔.has_fx.2 h.2))))

theorem proof_fx_join_le {ε₁ ε₂ : 𝓔.E Γ} {φ : Fx} (f₁ : (𝓔.fx ε₁).le φ) (f₂ : (𝓔.fx ε₂).le φ) :
    (𝓔.fx (𝓔.join ε₁ ε₂)).le φ :=
  Fx.le_iff.2 fun π hπ =>
    𝓔.has_fx.2 (𝓔.pred_join_mk π ε₁ ε₂ (𝓔.has_fx.1 (Fx.le_iff.1 f₁ π hπ))
      (𝓔.has_fx.1 (Fx.le_iff.1 f₂ π hπ)))

end CEffAlg9BA

variable {Sg : SpecsD16 I} {Ax : CAx9BA T}

section Follows

variable {R : Bool → CRuleD16 → Prop} {b : Bool} {Γ : Ctx S} {ξ : Comp Γ} {μ : Mode} {l : S.LTy}
  {L : LTyRD16 T.parts Γ l}

theorem CDerOn9BA.proof_eqRefl_reg (hS : ∀ c, c.isGen = true → R false c) {r : CTm9BA T Γ ξ l .reg}
    {P : CAssnD16 T Γ}
    {ε : 𝓔.E Γ} (h : CDerOn9BA Sg 𝓔 Ax R (.reg μ L r P ε)) : CDer9BA Sg 𝓔 Ax (.eqReg b L r r P) :=
  .reflReg (h.toMode_reg (hS _ rfl) (μ' := .part) fun e => nomatch e).toCDer

theorem CDerOn9BA.proof_eqRefl_lab (hS : ∀ c, c.isGen = true → R false c) {k : S.LTy}
    {t : CTm9BA T Γ ξ l (.lab k)}
    {M : LTyRD16 T.parts Γ k} (h : CDerOn9BA Sg 𝓔 Ax R (.lab μ L t M)) :
    CDer9BA Sg 𝓔 Ax (.eqLab b L t t M) :=
  .reflLab (h.toMode_lab (hS _ rfl) (μ' := .part) fun e => nomatch e).toCDer

theorem CDerOn9BA.proof_fixTotal_body_on (hS : ∀ c, c.isGen = true → R false c) {k k' : S.LTy} {O : S.Ty}
    {K : LTyRD16 T.parts Γ k} {M : LTyRD16 T.parts (O :: Γ) k'} {t : CTm9BA T Γ ξ (.prod k k') (.lab k')}
    (ρ : T.parts.ty O → T.parts.ty O → Prop)
    (hρ : ∀ (π : FinPerm 𝔸) m n, ρ m n → ρ (π • m) (π • n))
    (h : CDerOn9BA Sg 𝓔 Ax R (.lab μ (.prod K.wk (M.lower ρ hρ)) t.wkG M)) :
    CDerOn9BA Sg 𝓔 Ax R (.lab .part (.prod K M.ex) t M.ex) :=
  .exLab (hS _ rfl) .part (.narrowLab (hS _ rfl) .part
    (h.toMode_lab (hS _ rfl) (μ' := .part) fun e => nomatch e)
    (SubDD16.prod (SubDD16.refl _) (SubDD16.ex_wk_lower ρ hρ M)))

theorem CDerOn9BA.proof_fixTotal_body (hS : ∀ c, c.isGen = true → R false c) {k k' : S.LTy} {O : S.Ty}
    {K : LTyRD16 T.parts Γ k} {M : LTyRD16 T.parts (O :: Γ) k'} {t : CTm9BA T Γ ξ (.prod k k') (.lab k')}
    (ρ : T.parts.ty O → T.parts.ty O → Prop)
    (hρ : ∀ (π : FinPerm 𝔸) m n, ρ m n → ρ (π • m) (π • n))
    (h : CDerOn9BA Sg 𝓔 Ax R (.lab μ (.prod K.wk (M.lower ρ hρ)) t.wkG M)) :
    CDer9BA Sg 𝓔 Ax (.lab .part (.prod K M.ex) t M.ex) :=
  (h.proof_fixTotal_body_on hS ρ hρ).toCDer

theorem CDer9BA.proof_fixTotal_eq {k k' : S.LTy} {O : S.Ty} {K : LTyRD16 T.parts Γ k}
    {M : LTyRD16 T.parts (O :: Γ) k'} {t t' : CTm9BA T Γ ξ (.prod k k') (.lab k')}
    (ρ : T.parts.ty O → T.parts.ty O → Prop)
    (hρ : ∀ (π : FinPerm 𝔸) m n, ρ m n → ρ (π • m) (π • n))
    (e : CDer9BA Sg 𝓔 Ax (.eqLab b (.prod K.wk (M.lower ρ hρ)) t.wkG t'.wkG M)) :
    CDer9BA Sg 𝓔 Ax (.eqLab b (.prod K M.ex) t t' M.ex) :=
  .eqExLab (.eqNarrowLab e (SubDD16.prod (SubDD16.refl _) (SubDD16.ex_wk_lower ρ hρ M)))

variable (hS : ∀ c, c.isGen = true → R false c) (hI : ¬ R false .roInv)
  (hE : ¬ R false .eqEffectReg) (hE' : ¬ R false .eqEffectLab) (hP : CRuleD16.HasPart R)
  {Rel : CTmRel9BA T} (hsub : Rel.SubstClosed) {ν : Mode}
  (hb : ∀ j : CJudg9BA T 𝓔, CDerOn9BA Sg 𝓔 Ax R j → j.Follows Sg Ax R b ν Rel)

include hS hI hE hE' hP hsub hb

theorem CDerOn9BA.proof_follows {j : CJudg9BA T 𝓔} (h : CDerOn9BA Sg 𝓔 Ax R j) :
    j.Follows Sg Ax R b ν fun _ _ _ _ => CTm9BA.Cong Rel := by
  suffices key : CDerOn9BA Sg 𝓔 Ax R j → j.Follows Sg Ax R b ν fun _ _ _ _ => CTm9BA.Cong Rel from key h
  induction h with
  -- label terms: the formers
  | fst hc μ h ih =>
    refine fun h₀ hν t' hs => ?_
    cases hs with
    | base hr => exact hb _ h₀ hν _ hr
    | fst hs =>
      obtain ⟨e, d⟩ := ih h hν _ hs
      exact ⟨.congFst e, .fst hc ν d⟩
  | snd hc μ h ih =>
    refine fun h₀ hν t' hs => ?_
    cases hs with
    | base hr => exact hb _ h₀ hν _ hr
    | snd hs =>
      obtain ⟨e, d⟩ := ih h hν _ hs
      exact ⟨.congSnd e, .snd hc ν d⟩
  | pair hc μ h₁ h₂ ih₁ ih₂ =>
    refine fun h₀ hν t' hs => ?_
    cases hs with
    | base hr => exact hb _ h₀ hν _ hr
    | pairL _ hs =>
      obtain ⟨e, d⟩ := ih₁ h₁ hν _ hs
      exact ⟨.congPair e (h₂.proof_eqRefl_lab hS), .pair hc ν d (h₂.toMode_lab (hS _ rfl) hν)⟩
    | pairR _ hs =>
      obtain ⟨e, d⟩ := ih₂ h₂ hν _ hs
      exact ⟨.congPair (h₁.proof_eqRefl_lab hS) e, .pair hc ν (h₁.toMode_lab (hS _ rfl) hν) d⟩
  | lam hc μ h ih =>
    refine fun h₀ hν t' hs => ?_
    cases hs with
    | base hr => exact hb _ h₀ hν _ hr
    | lam hs =>
      obtain ⟨e, ε', d, f⟩ := ih h hν _ hs
      exact ⟨.congLam _ e, .subLab (hS _ rfl) ν (.lam hc ν d) (.arr (fun _ _ hw => hw) f)⟩
  | fix hc h₁ h₂ ih₁ ih₂ =>
    refine fun h₀ hν t' hs => ?_
    obtain rfl := hν.eq_part
    cases hs with
    | base hr => exact hb _ h₀ hν _ hr
    | fixL _ hs =>
      obtain ⟨e, d⟩ := ih₁ h₁ hν _ hs
      exact ⟨.congFix e (h₂.proof_eqRefl_lab hS), .fix hc d h₂⟩
    | fixR _ hs =>
      obtain ⟨e, d⟩ := ih₂ h₂ hν _ hs
      exact ⟨.congFix (h₁.proof_eqRefl_lab hS) e, .fix hc h₁ d⟩
  | fixTotal hc ρ hρ hwf h₁ h₂ ih₁ ih₂ =>
    refine fun h₀ hν t' hs => ?_
    cases hs with
    | base hr => exact hb _ h₀ hν _ hr
    | fixL _ hs =>
      obtain ⟨e, d⟩ := ih₁ h₁ hν _ hs
      refine ⟨.congFix e (.reflLab (h₂.proof_fixTotal_body hS ρ hρ)), ?_⟩
      cases ν with
      | tot => exact .fixTotal hc ρ hρ hwf d h₂
      | part => exact .fix (hP.1 hc) d (h₂.proof_fixTotal_body_on hS ρ hρ)
    | fixR _ hs =>
      obtain ⟨e, d⟩ := ih₂ h₂ hν _ (hs.proof_wkG hsub)
      refine ⟨.congFix (h₁.proof_eqRefl_lab hS) (CDer9BA.proof_fixTotal_eq ρ hρ e), ?_⟩
      cases ν with
      | tot => exact .fixTotal hc ρ hρ hwf h₁ d
      | part => exact .fix (hP.1 hc) (.forgetLab (hS _ rfl) h₁) (d.proof_fixTotal_body_on hS ρ hρ)
  | sletLab hc μ h₁ h₂ ih₁ ih₂ =>
    refine fun h₀ hν t' hs => ?_
    cases hs with
    | base hr => exact hb _ h₀ hν _ hr
    | sletL _ hs =>
      obtain ⟨e, d⟩ := ih₁ h₁ hν _ hs
      exact ⟨.congSletLab e (h₂.proof_eqRefl_lab hS), .sletLab hc ν d (h₂.toMode_lab (hS _ rfl) hν)⟩
    | sletR _ hs =>
      obtain ⟨e, d⟩ := ih₂ h₂ hν _ hs
      exact ⟨.congSletLab (h₁.proof_eqRefl_lab hS) e, .sletLab hc ν (h₁.toMode_lab (hS _ rfl) hν) d⟩
  -- label terms: the structural rules
  | forgetLab hc h ih =>
    refine fun _ hν t' hs => ?_
    obtain rfl := hν.eq_part
    exact ih h (Mode.Below.part _) _ hs
  | subLab hc μ h hM ih =>
    refine fun _ hν t' hs => ?_
    obtain ⟨e, d⟩ := ih h hν _ hs
    exact ⟨.eqSubLab e hM, .subLab hc ν d hM⟩
  | narrowLab hc μ h hL ih =>
    refine fun _ hν t' hs => ?_
    obtain ⟨e, d⟩ := ih h hν _ hs
    exact ⟨.eqNarrowLab e hL, .narrowLab hc ν d hL⟩
  | meet hc μ h₁ h₂ ih₁ ih₂ =>
    refine fun _ hν t' hs => ?_
    obtain ⟨e₁, d₁⟩ := ih₁ h₁ hν _ hs
    obtain ⟨e₂, d₂⟩ := ih₂ h₂ hν _ hs
    exact ⟨.eqMeet e₁ e₂, .meet hc ν d₁ d₂⟩
  | frameLab hc μ h F ih =>
    refine fun _ hν t' hs => ?_
    obtain ⟨e, d⟩ := ih h hν _ hs
    exact ⟨.eqFrameLab e F, .frameLab hc ν d F⟩
  | exLab hc μ h ih =>
    refine fun _ hν t' hs => ?_
    obtain ⟨e, d⟩ := ih h hν _ (hs.proof_wkG hsub)
    exact ⟨.eqExLab e, .exLab hc ν d⟩
  | thenLab hc μ h δ ih =>
    refine fun _ hν t' hs => ?_
    obtain ⟨e, d⟩ := ih h hν _ hs
    exact ⟨.effLab e (LTyRD16.set_seq _ _ _).symm (LTyRD16.set_seq _ _ _).symm, .thenLab hc ν d δ⟩
  | eqEffectLab hc => exact absurd hc hE'
  -- regions: the formers
  | app hc μ h v hφ ih =>
    refine fun h₀ hν r' hs => ?_
    cases hs with
    | base hr => exact hb _ h₀ hν _ hr
    | app _ hs =>
      obtain ⟨e, d⟩ := ih h hν _ hs
      exact ⟨.congApp e v, _, .app hc ν d v hφ, Fx.le_refl _⟩
  | let_ hc μ h ih =>
    refine fun h₀ hν r' hs => ?_
    cases hs with
    | base hr => exact hb _ h₀ hν _ hr
    | let_ _ hs =>
      obtain ⟨e, ε', d, f⟩ := ih h hν _ hs
      obtain ⟨δ, hδ, fδ⟩ := CEffAlg9BA.proof_wkBound_of _ f
      exact ⟨.congLet e, δ, .let_ hc ν (.subEffectReg (hS _ rfl) ν d hδ), fδ⟩
  | letpair hc μ h ih =>
    refine fun h₀ hν r' hs => ?_
    cases hs with
    | base hr => exact hb _ h₀ hν _ hr
    | letpair _ hs =>
      obtain ⟨e, ε', d, f⟩ := ih h hν _ hs
      obtain ⟨δ₁, hδ₁, fδ₁⟩ := CEffAlg9BA.proof_wkBound_of _ f
      obtain ⟨δ, hδ, fδ⟩ := CEffAlg9BA.proof_wkBound_of AssnD16.top fδ₁
      exact ⟨.congLetpair e, δ, .letpair hc ν (.subEffectReg (hS _ rfl) ν d
        (𝓔.le_trans hδ₁ (𝓔.le_conseq (CEffAlg9BA.le_wk hδ) fun _ _ _ => trivial))), fδ⟩
  | case hc μ h₁ h₂ ih₁ ih₂ =>
    refine fun h₀ hν r' hs => ?_
    cases hs with
    | base hr => exact hb _ h₀ hν _ hr
    | caseL _ _ hs =>
      obtain ⟨e, ε'', d, f⟩ := ih₁ h₁ hν _ hs
      obtain ⟨δ, hδ, fδ⟩ := CEffAlg9BA.proof_wkBound_of _ f
      exact ⟨.congCase e (h₂.proof_eqRefl_reg hS), _,
        .case hc ν (.subEffectReg (hS _ rfl) ν d hδ) (h₂.toMode_reg (hS _ rfl) hν),
        CEffAlg9BA.proof_fx_join_left fδ _⟩
    | caseR _ _ hs =>
      obtain ⟨e, ε'', d, f⟩ := ih₂ h₂ hν _ hs
      obtain ⟨δ, hδ, fδ⟩ := CEffAlg9BA.proof_wkBound_of _ f
      exact ⟨.congCase (h₁.proof_eqRefl_reg hS) e, _,
        .case hc ν (h₁.toMode_reg (hS _ rfl) hν) (.subEffectReg (hS _ rfl) ν d hδ),
        CEffAlg9BA.proof_fx_join_right _ fδ⟩
  | sletReg hc μ h₁ h₂ ih₁ ih₂ =>
    refine fun h₀ hν r' hs => ?_
    cases hs with
    | base hr => exact hb _ h₀ hν _ hr
    | sletL _ hs =>
      obtain ⟨e, d⟩ := ih₁ h₁ hν _ hs
      exact ⟨.congSletReg e (h₂.proof_eqRefl_reg hS), _,
        .sletReg hc ν d (h₂.toMode_reg (hS _ rfl) hν), Fx.le_refl _⟩
    | sletR _ hs =>
      obtain ⟨e, ε', d, f⟩ := ih₂ h₂ hν _ hs
      exact ⟨.congSletReg (h₁.proof_eqRefl_lab hS) e, _,
        .sletReg hc ν (h₁.toMode_lab (hS _ rfl) hν) d, f⟩
  | op hc μ v e h ih =>
    refine fun h₀ hν r' hs => ?_
    cases hs with
    | base hr => exact hb _ h₀ hν _ hr
    | op _ _ hs =>
      obtain ⟨eq, ε', d, f⟩ := ih h hν _ hs
      obtain ⟨δ, hδ, fδ⟩ := CEffAlg9BA.proof_wkBound_of _ f
      exact ⟨.congOp v e eq, _, .op hc ν v e (.subEffectReg (hS _ rfl) ν d hδ),
        CEffAlg9BA.proof_fx_seq_right _ fδ⟩
  | opFresh hc μ v e hf h ih =>
    refine fun h₀ hν r' hs => ?_
    cases hs with
    | base hr => exact hb _ h₀ hν _ hr
    | op _ _ hs =>
      obtain ⟨eq, ε', d, f⟩ := ih h hν _ hs
      obtain ⟨δ, hδ, fδ⟩ := CEffAlg9BA.proof_wkBound_of _ f
      exact ⟨.congOpFresh v e hf eq, _, .opFresh hc ν v e hf (.subEffectReg (hS _ rfl) ν d hδ),
        CEffAlg9BA.proof_fx_seq_right _ fδ⟩
  | observe hc μ e hfun h ih =>
    refine fun h₀ hν r' hs => ?_
    cases hs with
    | base hr => exact hb _ h₀ hν _ hr
    | observe _ _ hs =>
      obtain ⟨eq, ε', d, f⟩ := ih h hν _ hs
      obtain ⟨δ, hδ, fδ⟩ := CEffAlg9BA.proof_wkBound_of _ f
      exact ⟨.congObserve e hfun eq, _, .observe hc ν e hfun (.subEffectReg (hS _ rfl) ν d hδ),
        CEffAlg9BA.proof_fx_seq_right _ fδ⟩
  -- regions: the structural rules
  | conseq hc μ h hP ih =>
    refine fun _ hν r' hs => ?_
    obtain ⟨e, ε', d, f⟩ := ih h hν _ hs
    exact ⟨.eqConseq e hP, _, .conseq hc ν d hP, f⟩
  | narrowReg hc μ h hL ih =>
    refine fun _ hν r' hs => ?_
    obtain ⟨e, ε', d, f⟩ := ih h hν _ hs
    exact ⟨.eqNarrowReg e hL, _, .narrowReg hc ν d hL, f⟩
  | or hc μ h₁ h₂ ih₁ ih₂ =>
    refine fun _ hν r' hs => ?_
    obtain ⟨e₁, ε₁, d₁, f₁⟩ := ih₁ h₁ hν _ hs
    obtain ⟨e₂, ε₂, d₂, f₂⟩ := ih₂ h₂ hν _ hs
    exact ⟨.eqOr e₁ e₂, 𝓔.join ε₁ ε₂,
      .or hc ν (.subEffectReg (hS _ rfl) ν d₁ (𝓔.le_join_left _ _ _))
        (.subEffectReg (hS _ rfl) ν d₂ (𝓔.le_join_right _ _ _)), CEffAlg9BA.proof_fx_join_le f₁ f₂⟩
  | bot hc μ => exact fun _ _ r' _ => ⟨.eqBot, _, .bot hc ν, Fx.le_refl _⟩
  | frameReg hc μ h F ih =>
    refine fun _ hν r' hs => ?_
    obtain ⟨e, ε', d, f⟩ := ih h hν _ hs
    exact ⟨.eqFrameReg e F, _, .frameReg hc ν d F, f⟩
  | exReg hc μ h ih =>
    refine fun _ hν r' hs => ?_
    obtain ⟨e, ε', d, f⟩ := ih h hν _ (hs.proof_wkG hsub)
    obtain ⟨δ, hδ, fδ⟩ := CEffAlg9BA.proof_wkBound_of _ f
    exact ⟨.eqEx e, δ, .exReg hc ν (.subEffectReg (hS _ rfl) ν d hδ), fδ⟩
  | forgetReg hc h ih =>
    refine fun _ hν r' hs => ?_
    obtain rfl := hν.eq_part
    exact ih h (Mode.Below.part _) _ hs
  | subEffectReg hc μ h hle ih =>
    refine fun _ hν r' hs => ?_
    obtain ⟨e, ε', d, f⟩ := ih h hν _ hs
    exact ⟨e, _, d, f.trans (𝓔.fx_le hle)⟩
  | thenReg hc μ h δ ih =>
    refine fun _ hν r' hs => ?_
    obtain ⟨e, ε', d, f⟩ := ih h hν _ hs
    exact ⟨.effReg e (LTyRD16.set_seq _ _ _).symm, _, .thenReg hc ν d δ, CEffAlg9BA.proof_fx_seq_left f δ⟩
  | roInv hc => exact absurd hc hI
  | eqEffectReg hc => exact absurd hc hE
  -- the formers of threads have no subterm under a former of the closure, and the equations have
  -- no typing
  | _ =>
    first
      | exact fun _ => trivial
      | (refine fun h₀ hν r' hs => ?_
         cases hs with
         | base hr => exact hb _ h₀ hν _ hr)

theorem CDerOn9BA.proof_follows_steps_reg {r r' : CTm9BA T Γ ξ l .reg} {P : CAssnD16 T Γ} {ε : 𝓔.E Γ}
    (h : CDerOn9BA Sg 𝓔 Ax R (.reg μ L r P ε)) (hν : Mode.Below ν μ) (hs : CTm9BA.Steps Rel r r') :
    CDer9BA Sg 𝓔 Ax (.eqReg b L r r' P) ∧
      ∃ ε' : 𝓔.E Γ, CDerOn9BA Sg 𝓔 Ax R (.reg ν L r' P ε') ∧ (𝓔.fx ε').le (𝓔.fx ε) := by
  induction hs with
  | refl => exact ⟨h.proof_eqRefl_reg hS, ε, h.toMode_reg (hS _ rfl) hν, Fx.le_refl _⟩
  | tail _ hc ih =>
    obtain ⟨e, ε₁, d, f⟩ := ih
    obtain ⟨e', ε₂, d', f'⟩ :=
      CDerOn9BA.proof_follows hS hI hE hE' hP hsub hb d (Mode.Below.refl _) _ hc
    exact ⟨.transReg e e', ε₂, d', f'.trans f⟩

theorem CDerOn9BA.proof_follows_steps_lab {k : S.LTy} {t t' : CTm9BA T Γ ξ l (.lab k)} {M : LTyRD16 T.parts Γ k}
    (h : CDerOn9BA Sg 𝓔 Ax R (.lab μ L t M)) (hν : Mode.Below ν μ) (hs : CTm9BA.Steps Rel t t') :
    CDer9BA Sg 𝓔 Ax (.eqLab b L t t' M) ∧ CDerOn9BA Sg 𝓔 Ax R (.lab ν L t' M) := by
  induction hs with
  | refl => exact ⟨h.proof_eqRefl_lab hS, h.toMode_lab (hS _ rfl) hν⟩
  | tail _ hc ih =>
    obtain ⟨e, d⟩ := ih
    obtain ⟨e', d'⟩ := CDerOn9BA.proof_follows hS hI hE hE' hP hsub hb d (Mode.Below.refl _) _ hc
    exact ⟨.transLab e e', d'⟩

end Follows

theorem CTm9BA.Beta.proof_substClosed (ν : Mode) : (CTm9BA.Beta (T := T) ν).SubstClosed := by
  intro Γ Δ ξ ζ l P u u' σ h
  cases h with
  | let_ v r => simp only [CTm9BA.subst, CTm9BA.subst_subst₁]; exact .let_ _ _
  | letpair v w r => simp only [CTm9BA.subst, CTm9BA.subst_subst₂, Tm.subst]; exact .letpair _ _ _
  | caseL v r₁ r₂ => simp only [CTm9BA.subst, CTm9BA.subst_subst₁, Tm.subst]; exact .caseL _ _ _
  | caseR v r₁ r₂ => simp only [CTm9BA.subst, CTm9BA.subst_subst₁, Tm.subst]; exact .caseR _ _ _
  | fst t s => simp only [CTm9BA.subst]; exact .fst _ _
  | snd t s => simp only [CTm9BA.subst]; exact .snd _ _
  | app r v => simp only [CTm9BA.subst, CTm9BA.subst_subst₁]; exact .app _ _
  | slet t u => simp only [CTm9BA.subst, CTm9BA.ssubst_subst]; exact .slet _ _
  | fix s t => simp only [CTm9BA.subst, CTm9BA.ssubst_subst]; exact .fix _ _

theorem CTm9BA.Beta.proof_part {ν : Mode} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {P : S.CTy}
    {u u' : CTm9BA T Γ ξ l P}
    (h : CTm9BA.Beta ν Γ ξ l P u u') : CTm9BA.Beta .part Γ ξ l P u u' := by
  cases h with
  | let_ v r => exact .let_ v r
  | letpair v w r => exact .letpair v w r
  | caseL v r₁ r₂ => exact .caseL v r₁ r₂
  | caseR v r₁ r₂ => exact .caseR v r₁ r₂
  | fst t s => exact .fst t s
  | snd t s => exact .snd t s
  | app r v => exact .app r v
  | slet t u => exact .slet t u
  | fix s t => exact .fix s t

section Beta

variable {Sg : SpecsD16 I} {Ax : CAx9BA T} {R : Bool → CRuleD16 → Prop} {b : Bool}
  (hS : ∀ c, c.isGen = true → R false c) (hI : ¬ R false .roInv) (hE : ¬ R false .eqEffectReg)
  (hE' : ¬ R false .eqEffectLab) (hP : CRuleD16.HasPart R) {ν : Mode}
  (hF : ν = .part → R false .pair)

include hS hI hE hE' hP hF

theorem CTm9BA.Beta.proof_follows :
    ∀ j : CJudg9BA T 𝓔, CDerOn9BA Sg 𝓔 Ax R j → j.Follows Sg Ax R b ν (CTm9BA.Beta ν)
  | .reg μ L r P ε, h => fun hν r' hr => by
    have hp := (h.toMode_reg (hS _ rfl) (μ' := .part) fun e => nomatch e).toCDer
    have hn := h.toMode_reg (hS _ rfl) hν
    cases hr with
    | let_ v r =>
      have h' := hn.let_beta hS hI hE hE'
      exact ⟨.letBeta hp (h'.toMode_reg (hS _ rfl) (μ' := .part) fun e => nomatch e).toCDer,
        ε, h', Fx.le_refl _⟩
    | letpair v w r =>
      have h' := hn.prod_beta hS hI hE hE'
      exact ⟨.prodBeta hp (h'.toMode_reg (hS _ rfl) (μ' := .part) fun e => nomatch e).toCDer,
        ε, h', Fx.le_refl _⟩
    | caseL v r₁ r₂ =>
      have h' := hn.sum_beta_l hS hI hE hE'
      exact ⟨.sumBetaL hp (h'.toMode_reg (hS _ rfl) (μ' := .part) fun e => nomatch e).toCDer,
        ε, h', Fx.le_refl _⟩
    | caseR v r₁ r₂ =>
      have h' := hn.sum_beta_r hS hI hE hE'
      exact ⟨.sumBetaR hp (h'.toMode_reg (hS _ rfl) (μ' := .part) fun e => nomatch e).toCDer,
        ε, h', Fx.le_refl _⟩
    | app r v =>
      obtain ⟨ε', h', f⟩ := hn.arr_beta hS hI hE hE'
      exact ⟨.arrBeta hp (h'.toMode_reg (hS _ rfl) (μ' := .part) fun e => nomatch e).toCDer,
        ε', h', f⟩
    | slet t u =>
      have h' := hn.slet_beta_on (.of_noEqEffect hS hP hE hE') (fun _ _ hc => hc) hS hI hE hE'
      exact ⟨.stoupBetaReg hp (h'.toMode_reg (hS _ rfl) (μ' := .part) fun e => nomatch e).toCDer,
        ε, h', Fx.le_refl _⟩
  | .lab μ L t M, h => fun hν t' hr => by
    have hp := (h.toMode_lab (hS _ rfl) (μ' := .part) fun e => nomatch e).toCDer
    have hn := h.toMode_lab (hS _ rfl) hν
    cases hr with
    | fst t s =>
      have h' := hn.and_beta1 hS hI hE hE'
      exact ⟨.andBeta1 hp (h'.toMode_lab (hS _ rfl) (μ' := .part) fun e => nomatch e).toCDer, h'⟩
    | snd t s =>
      have h' := hn.and_beta2 hS hI hE hE'
      exact ⟨.andBeta2 hp (h'.toMode_lab (hS _ rfl) (μ' := .part) fun e => nomatch e).toCDer, h'⟩
    | slet t u =>
      have h' := hn.slet_beta_lab_on (.of_noEqEffect hS hP hE hE') (fun _ _ hc => hc) hS hI hE hE'
      exact ⟨.stoupBetaLab hp (h'.toMode_lab (hS _ rfl) (μ' := .part) fun e => nomatch e).toCDer,
        h'⟩
    | fix s t =>
      have h' := h.fix_beta_on (.of_noEqEffect hS hP hE hE') (fun _ _ hc => hc) hS hI hE hE'
        (hF rfl)
      exact ⟨.fixBeta hp h'.toCDer, h'⟩
  | .eqReg .., _ => trivial
  | .eqLab .., _ => trivial

end Beta

end Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.ModelD16 𝔸 S W}

namespace Ref

variable {T : ThrModelD16 I}

theorem _root_.SSA.LBeta.proof_emb9BA (T : ThrModelD16 I) {ν : Mode} {Γ : Ctx S} {L : S.LTy} {P : S.CTy}
    {u u' : LTm S Γ L P} (h : LBeta ν u u') :
    CTm9BA.Cong (CTm9BA.Beta ν) (u.emb9BA T) (u'.emb9BA T) := by
  induction h with
  | let_beta v r => simp only [LTm.emb9BA, LTm.emb_subst₁]; exact .base (.let_ _ _)
  | letpair_beta v w r =>
    simp only [LTm.emb9BA, LTm.emb_subst₂, Tm.ofAll, Tm.ren]; exact .base (.letpair _ _ _)
  | case_beta_l v r₁ r₂ =>
    simp only [LTm.emb9BA, LTm.emb_subst₁, Tm.ofAll, Tm.ren]; exact .base (.caseL _ _ _)
  | case_beta_r v r₁ r₂ =>
    simp only [LTm.emb9BA, LTm.emb_subst₁, Tm.ofAll, Tm.ren]; exact .base (.caseR _ _ _)
  | fst_pair t s => exact .base (.fst _ _)
  | snd_pair t s => exact .base (.snd _ _)
  | arr_beta r v => simp only [LTm.emb9BA, LTm.emb_subst₁]; exact .base (.app _ _)
  | fst _ ih => exact .fst ih
  | snd _ ih => exact .snd ih
  | pairL s _ ih => exact .pairL _ ih
  | pairR t _ ih => exact .pairR _ ih
  | lam _ ih => exact .lam ih
  | fixL t _ ih => exact .fixL _ ih
  | fixR s _ ih => exact .fixR _ ih
  | app v _ ih => exact .app _ ih
  | let_ v _ ih => exact .let_ _ ih
  | op f v _ ih => exact .op f _ ih
  | letpair v _ ih => exact .letpair _ ih
  | caseL v r₂ _ ih => exact .caseL _ _ ih
  | caseR v r₁ _ ih => exact .caseR _ _ ih
  | sletL u _ ih => exact .sletL _ ih
  | sletR t _ ih => exact .sletR _ ih
  | slet_beta t u => simp only [LTm.emb9BA, LTm.emb_ssubst9BA]; exact .base (.slet _ _)
  | fix_beta s t => simp only [LTm.emb9BA, LTm.emb_ssubst9BA]; exact .base (.fix _ _)

end Ref

end SSA
