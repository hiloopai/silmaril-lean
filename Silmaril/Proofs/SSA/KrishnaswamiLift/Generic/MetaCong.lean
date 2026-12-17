module

public import Silmaril.SSA.KrishnaswamiLift.Generic.MetaCong.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/MetaCong.lean
   Revision 2cf150eaba886f3be0bd3ebb420418dd3dac3aef. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.V2cf150ea.Ref

open Designated Designated.Ref Nom SepAlg
open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Specified.Ref (OpSpecs)
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {T : ThrModel I 𝒩}

variable {𝓔 : CEffAlg T}

variable {𝒪 : OpSpecs T} {Ax : CAx T}

section Follows

variable {R : Bool → CRuleD16 → Prop} {b : Bool} {Γ : Ctx S} {ξ : Comp Γ} {μ : Mode} {l : S.LTy}
  {L : LTyR T.parts Γ l}

theorem Proofs.CDerOn.eqRefl_reg (hS : ∀ c, c.isGen = true → R false c) {r : CTm T Γ ξ l .reg}
    {P : CAssn T Γ}
    {ε : 𝓔.E Γ} (h : CDerOn 𝒪 𝓔 Ax R (.reg μ L r P ε)) : CDer 𝒪 𝓔 Ax (.eqReg b L r r P) :=
  .reflReg (h.toMode_reg (hS _ rfl) (μ' := .part) fun e => nomatch e).toCDer

theorem Proofs.CDerOn.eqRefl_lab (hS : ∀ c, c.isGen = true → R false c) {k : S.LTy}
    {t : CTm T Γ ξ l (.lab k)}
    {M : LTyR T.parts Γ k} (h : CDerOn 𝒪 𝓔 Ax R (.lab μ L t M)) :
    CDer 𝒪 𝓔 Ax (.eqLab b L t t M) :=
  .reflLab (h.toMode_lab (hS _ rfl) (μ' := .part) fun e => nomatch e).toCDer

theorem Proofs.CDerOn.fixTotal_body_on (hS : ∀ c, c.isGen = true → R false c) {k k' : S.LTy} {O : S.Ty}
    {K : LTyR T.parts Γ k} {M : LTyR T.parts (O :: Γ) k'} {t : CTm T Γ ξ (.prod k k') (.lab k')}
    (ρ : T.parts.ty O → T.parts.ty O → Prop)
    (hρ : ∀ (π : FinPerm 𝔸) m n, ρ m n → ρ (π • m) (π • n))
    (h : CDerOn 𝒪 𝓔 Ax R (.lab μ (.prod K.wk (M.lower ρ hρ)) t.wkG M)) :
    CDerOn 𝒪 𝓔 Ax R (.lab .part (.prod K M.ex) t M.ex) :=
  .exLab (hS _ rfl) .part (.narrowLab (hS _ rfl) .part
    (h.toMode_lab (hS _ rfl) (μ' := .part) fun e => nomatch e)
    (SubD.prod (SubD.refl _) (SubD.ex_wk_lower ρ hρ M)))

theorem Proofs.CDerOn.fixTotal_body (hS : ∀ c, c.isGen = true → R false c) {k k' : S.LTy} {O : S.Ty}
    {K : LTyR T.parts Γ k} {M : LTyR T.parts (O :: Γ) k'} {t : CTm T Γ ξ (.prod k k') (.lab k')}
    (ρ : T.parts.ty O → T.parts.ty O → Prop)
    (hρ : ∀ (π : FinPerm 𝔸) m n, ρ m n → ρ (π • m) (π • n))
    (h : CDerOn 𝒪 𝓔 Ax R (.lab μ (.prod K.wk (M.lower ρ hρ)) t.wkG M)) :
    CDer 𝒪 𝓔 Ax (.lab .part (.prod K M.ex) t M.ex) :=
  (Proofs.CDerOn.fixTotal_body_on hS ρ hρ h).toCDer

theorem Proofs.CDer.fixTotal_eq {k k' : S.LTy} {O : S.Ty} {K : LTyR T.parts Γ k}
    {M : LTyR T.parts (O :: Γ) k'} {t t' : CTm T Γ ξ (.prod k k') (.lab k')}
    (ρ : T.parts.ty O → T.parts.ty O → Prop)
    (hρ : ∀ (π : FinPerm 𝔸) m n, ρ m n → ρ (π • m) (π • n))
    (e : CDer 𝒪 𝓔 Ax (.eqLab b (.prod K.wk (M.lower ρ hρ)) t.wkG t'.wkG M)) :
    CDer 𝒪 𝓔 Ax (.eqLab b (.prod K M.ex) t t' M.ex) :=
  .eqExLab (.eqNarrowLab e (SubD.prod (SubD.refl _) (SubD.ex_wk_lower ρ hρ M)))

variable (hS : ∀ c, c.isGen = true → R false c) (hI : ¬ R false .roInv)
  (hE : ¬ R false .eqEffectReg) (hE' : ¬ R false .eqEffectLab) (hP : CRuleD16.HasPart R)
  {Rel : CTmRel T} (hsub : Rel.SubstClosed) {ν : Mode}
  (hb : ∀ j : CJudg T 𝓔, CDerOn 𝒪 𝓔 Ax R j → CJudg.Follows 𝒪 Ax R b ν Rel j)
include hS hI hE hE' hP hsub hb

theorem Proofs.CDerOn.follows {j : CJudg T 𝓔} (h : CDerOn 𝒪 𝓔 Ax R j) :
    CJudg.Follows 𝒪 Ax R b ν (fun _ _ _ _ => CTm.Cong Rel) j := by
  suffices key : CDerOn 𝒪 𝓔 Ax R j → CJudg.Follows 𝒪 Ax R b ν (fun _ _ _ _ => CTm.Cong Rel) j from key h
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
      exact ⟨.congPair e ((Proofs.CDerOn.eqRefl_lab (h := h₂)) hS), .pair hc ν d (h₂.toMode_lab (hS _ rfl) hν)⟩
    | pairR _ hs =>
      obtain ⟨e, d⟩ := ih₂ h₂ hν _ hs
      exact ⟨.congPair ((Proofs.CDerOn.eqRefl_lab (h := h₁)) hS) e, .pair hc ν (h₁.toMode_lab (hS _ rfl) hν) d⟩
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
      exact ⟨.congFix e ((Proofs.CDerOn.eqRefl_lab (h := h₂)) hS), .fix hc d h₂⟩
    | fixR _ hs =>
      obtain ⟨e, d⟩ := ih₂ h₂ hν _ hs
      exact ⟨.congFix ((Proofs.CDerOn.eqRefl_lab (h := h₁)) hS) e, .fix hc h₁ d⟩
  | fixTotal hc ρ hρ hwf h₁ h₂ ih₁ ih₂ =>
    refine fun h₀ hν t' hs => ?_
    cases hs with
    | base hr => exact hb _ h₀ hν _ hr
    | fixL _ hs =>
      obtain ⟨e, d⟩ := ih₁ h₁ hν _ hs
      refine ⟨.congFix e (.reflLab (Proofs.CDerOn.fixTotal_body hS ρ hρ h₂)), ?_⟩
      cases ν with
      | tot => exact .fixTotal hc ρ hρ hwf d h₂
      | part => exact .fix (hP.1 hc) d (Proofs.CDerOn.fixTotal_body_on hS ρ hρ h₂)
    | fixR _ hs =>
      obtain ⟨e, d⟩ := ih₂ h₂ hν _ (hs.wkG hsub)
      refine ⟨.congFix ((Proofs.CDerOn.eqRefl_lab (h := h₁)) hS) (Proofs.CDer.fixTotal_eq ρ hρ e), ?_⟩
      cases ν with
      | tot => exact .fixTotal hc ρ hρ hwf h₁ d
      | part => exact .fix (hP.1 hc) (.forgetLab (hS _ rfl) h₁) (Proofs.CDerOn.fixTotal_body_on hS ρ hρ d)
  | sletLab hc μ h₁ h₂ ih₁ ih₂ =>
    refine fun h₀ hν t' hs => ?_
    cases hs with
    | base hr => exact hb _ h₀ hν _ hr
    | sletL _ hs =>
      obtain ⟨e, d⟩ := ih₁ h₁ hν _ hs
      exact ⟨.congSletLab e ((Proofs.CDerOn.eqRefl_lab (h := h₂)) hS), .sletLab hc ν d (h₂.toMode_lab (hS _ rfl) hν)⟩
    | sletR _ hs =>
      obtain ⟨e, d⟩ := ih₂ h₂ hν _ hs
      exact ⟨.congSletLab ((Proofs.CDerOn.eqRefl_lab (h := h₁)) hS) e, .sletLab hc ν (h₁.toMode_lab (hS _ rfl) hν) d⟩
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
    obtain ⟨e, d⟩ := ih h hν _ (hs.wkG hsub)
    exact ⟨.eqExLab e, .exLab hc ν d⟩
  | thenLab hc μ h δ ih =>
    refine fun _ hν t' hs => ?_
    obtain ⟨e, d⟩ := ih h hν _ hs
    exact ⟨.effLab e (LTyR.set_seq _ _ _).symm (LTyR.set_seq _ _ _).symm, .thenLab hc ν d δ⟩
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
      obtain ⟨δ, hδ, fδ⟩ := Vff77e904.Ref.CEffAlg.wkBound_of _ f
      exact ⟨.congLet e, δ, .let_ hc ν (.subEffectReg (hS _ rfl) ν d hδ), fδ⟩
  | letpair hc μ h ih =>
    refine fun h₀ hν r' hs => ?_
    cases hs with
    | base hr => exact hb _ h₀ hν _ hr
    | letpair _ hs =>
      obtain ⟨e, ε', d, f⟩ := ih h hν _ hs
      obtain ⟨δ₁, hδ₁, fδ₁⟩ := Vff77e904.Ref.CEffAlg.wkBound_of _ f
      obtain ⟨δ, hδ, fδ⟩ := Vff77e904.Ref.CEffAlg.wkBound_of Assn.top fδ₁
      exact ⟨.congLetpair e, δ, .letpair hc ν (.subEffectReg (hS _ rfl) ν d
        (𝓔.le_trans hδ₁ (𝓔.le_conseq (Vff77e904.Ref.CEffAlg.le_wk hδ) fun _ _ _ => trivial))), fδ⟩
  | case hc μ h₁ h₂ ih₁ ih₂ =>
    refine fun h₀ hν r' hs => ?_
    cases hs with
    | base hr => exact hb _ h₀ hν _ hr
    | caseL _ _ hs =>
      obtain ⟨e, ε'', d, f⟩ := ih₁ h₁ hν _ hs
      obtain ⟨δ, hδ, fδ⟩ := Vff77e904.Ref.CEffAlg.wkBound_of _ f
      exact ⟨.congCase e ((Proofs.CDerOn.eqRefl_reg (h := h₂)) hS), _,
        .case hc ν (.subEffectReg (hS _ rfl) ν d hδ) (h₂.toMode_reg (hS _ rfl) hν),
        Vff77e904.Ref.CEffAlg.fx_join_left fδ _⟩
    | caseR _ _ hs =>
      obtain ⟨e, ε'', d, f⟩ := ih₂ h₂ hν _ hs
      obtain ⟨δ, hδ, fδ⟩ := Vff77e904.Ref.CEffAlg.wkBound_of _ f
      exact ⟨.congCase ((Proofs.CDerOn.eqRefl_reg (h := h₁)) hS) e, _,
        .case hc ν (h₁.toMode_reg (hS _ rfl) hν) (.subEffectReg (hS _ rfl) ν d hδ),
        Vff77e904.Ref.CEffAlg.fx_join_right _ fδ⟩
  | sletReg hc μ h₁ h₂ ih₁ ih₂ =>
    refine fun h₀ hν r' hs => ?_
    cases hs with
    | base hr => exact hb _ h₀ hν _ hr
    | sletL _ hs =>
      obtain ⟨e, d⟩ := ih₁ h₁ hν _ hs
      exact ⟨.congSletReg e ((Proofs.CDerOn.eqRefl_reg (h := h₂)) hS), _,
        .sletReg hc ν d (h₂.toMode_reg (hS _ rfl) hν), Fx.le_refl _⟩
    | sletR _ hs =>
      obtain ⟨e, ε', d, f⟩ := ih₂ h₂ hν _ hs
      exact ⟨.congSletReg ((Proofs.CDerOn.eqRefl_lab (h := h₁)) hS) e, _,
        .sletReg hc ν (h₁.toMode_lab (hS _ rfl) hν) d, f⟩
  | op hc μ a v e hside hex h ih =>
    refine fun h₀ hν r' hs => ?_
    cases hs with
    | base hr => exact hb _ h₀ hν _ hr
    | op _ _ hs =>
      obtain ⟨eq, ε', d, f⟩ := ih h hν _ hs
      obtain ⟨δ, hδ, fδ⟩ := Vff77e904.Ref.CEffAlg.wkBound_of _ f
      exact ⟨.congOp a v e hside hex eq, _,
        .op hc ν a v e hside hex (.subEffectReg (hS _ rfl) ν d hδ),
        Vff77e904.Ref.CEffAlg.fx_seq_right _ fδ⟩
  | opFresh hc μ a v e hf hside hex h ih =>
    refine fun h₀ hν r' hs => ?_
    cases hs with
    | base hr => exact hb _ h₀ hν _ hr
    | op _ _ hs =>
      obtain ⟨eq, ε', d, f⟩ := ih h hν _ hs
      obtain ⟨δ, hδ, fδ⟩ := Vff77e904.Ref.CEffAlg.wkBound_of _ f
      exact ⟨.congOpFresh a v e hf hside hex eq, _,
        .opFresh hc ν a v e hf hside hex (.subEffectReg (hS _ rfl) ν d hδ),
        Vff77e904.Ref.CEffAlg.fx_seq_right _ fδ⟩
  | observe hc μ e hfun hobs h ih =>
    refine fun h₀ hν r' hs => ?_
    cases hs with
    | base hr => exact hb _ h₀ hν _ hr
    | observe _ _ hs =>
      obtain ⟨eq, ε', d, f⟩ := ih h hν _ hs
      obtain ⟨δ, hδ, fδ⟩ := Vff77e904.Ref.CEffAlg.wkBound_of _ f
      exact ⟨.congObserve e hfun hobs eq, _, .observe hc ν e hfun hobs (.subEffectReg (hS _ rfl) ν d hδ),
        Vff77e904.Ref.CEffAlg.fx_seq_right _ fδ⟩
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
        (.subEffectReg (hS _ rfl) ν d₂ (𝓔.le_join_right _ _ _)), Vff77e904.Ref.CEffAlg.fx_join_le f₁ f₂⟩
  | bot hc μ => exact fun _ _ r' _ => ⟨.eqBot, _, .bot hc ν, Fx.le_refl _⟩
  | frameReg hc μ h F ih =>
    refine fun _ hν r' hs => ?_
    obtain ⟨e, ε', d, f⟩ := ih h hν _ hs
    exact ⟨.eqFrameReg e F, _, .frameReg hc ν d F, f⟩
  | exReg hc μ h ih =>
    refine fun _ hν r' hs => ?_
    obtain ⟨e, ε', d, f⟩ := ih h hν _ (hs.wkG hsub)
    obtain ⟨δ, hδ, fδ⟩ := Vff77e904.Ref.CEffAlg.wkBound_of _ f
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
    exact ⟨.effReg e (LTyR.set_seq _ _ _).symm, _, .thenReg hc ν d δ, Vff77e904.Ref.CEffAlg.fx_seq_left f δ⟩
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

theorem Proofs.CDerOn.follows_steps_reg {r r' : CTm T Γ ξ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (h : CDerOn 𝒪 𝓔 Ax R (.reg μ L r P ε)) (hν : Mode.Below ν μ) (hs : CTm.Steps Rel r r') :
    CDer 𝒪 𝓔 Ax (.eqReg b L r r' P) ∧
      ∃ ε' : 𝓔.E Γ, CDerOn 𝒪 𝓔 Ax R (.reg ν L r' P ε') ∧ (𝓔.fx ε').le (𝓔.fx ε) := by
  induction hs with
  | refl => exact ⟨(Proofs.CDerOn.eqRefl_reg (h := h)) hS, ε, h.toMode_reg (hS _ rfl) hν, Fx.le_refl _⟩
  | tail _ hc ih =>
    obtain ⟨e, ε₁, d, f⟩ := ih
    obtain ⟨e', ε₂, d', f'⟩ :=
      Proofs.CDerOn.follows hS hI hE hE' hP hsub hb d (Mode.Below.refl _) _ hc
    exact ⟨.transReg e e', ε₂, d', f'.trans f⟩

theorem Proofs.CDerOn.follows_steps_lab {k : S.LTy} {t t' : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k}
    (h : CDerOn 𝒪 𝓔 Ax R (.lab μ L t M)) (hν : Mode.Below ν μ) (hs : CTm.Steps Rel t t') :
    CDer 𝒪 𝓔 Ax (.eqLab b L t t' M) ∧ CDerOn 𝒪 𝓔 Ax R (.lab ν L t' M) := by
  induction hs with
  | refl => exact ⟨(Proofs.CDerOn.eqRefl_lab (h := h)) hS, h.toMode_lab (hS _ rfl) hν⟩
  | tail _ hc ih =>
    obtain ⟨e, d⟩ := ih
    obtain ⟨e', d'⟩ := Proofs.CDerOn.follows hS hI hE hE' hP hsub hb d (Mode.Below.refl _) _ hc
    exact ⟨.transLab e e', d'⟩

end Follows

section Beta

variable {𝒪 : OpSpecs T} {Ax : CAx T} {R : Bool → CRuleD16 → Prop} {b : Bool}
  (hS : ∀ c, c.isGen = true → R false c) (hI : ¬ R false .roInv) (hE : ¬ R false .eqEffectReg)
  (hE' : ¬ R false .eqEffectLab) (hP : CRuleD16.HasPart R) {ν : Mode}
  (hF : ν = .part → R false .pair)
include hS hI hE hE' hP hF

theorem Proofs.CTm.Beta.follows :
    ∀ j : CJudg T 𝓔, CDerOn 𝒪 𝓔 Ax R j → CJudg.Follows 𝒪 Ax R b ν (CTm.Beta ν) j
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

end SSA.V2cf150ea.Ref
