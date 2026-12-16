module

public import Silmaril.SSA.KrishnaswamiValidity.Conc.MetaStoup.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/MetaStoup.lean
   Revision 6e048a653d77c3682827cb4f9676d39c2986063a. See docs/ssa/ssa-v2/krishnaswami-validity.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {𝓔 : Graded.CEffAlg T} {Sg : SpecsD16 I} {Ax : CAx9BA T} {Γ : Ctx S}
      {ξ : Comp Γ}

theorem Graded.StoupRules.proof_all (hlaw : Graded.CLaw.SubstClosed 𝓔 Ax) :
    Graded.StoupRules Sg 𝓔 Ax (fun _ _ => True) where
  gen _ _ := trivial
  part := ⟨fun _ => trivial, fun _ => trivial, fun _ => trivial⟩
  wk h A := (h.toCDer.wk_lab hlaw A).toOn
  wkG h A := (h.toCDer.wkG_lab hlaw A).toOn
  frameLab h F := .frameLab trivial _ h F
  frameReg h F := .frameReg trivial _ h F
  eqEff _ _ _ := trivial

theorem Graded.StoupRules.proof_of_noEqEffect {R : Bool → CRuleD16 → Prop} (hS : ∀ c, c.isGen = true → R false c)
    (hP : CRuleD16.HasPart R) (hE : ¬ R false .eqEffectReg) (hE' : ¬ R false .eqEffectLab) :
    Graded.StoupRules Sg 𝓔 Ax R where
  gen := hS
  part := hP
  wk h A := h.wk_typing (hS _ rfl) hE hE' trivial A
  wkG h A := h.wkG_typing (hS _ rfl) hE hE' trivial A
  frameLab h F := ((h.typing hE hE' trivial).frame_lab (fun _ hl => absurd hl.2 (by decide))
    (fun _ hl => absurd hl.2 (by decide)) F).mono fun _ _ hc => hc.1.1
  frameReg h F := ((h.typing hE hE' trivial).frame_reg (fun _ hl => absurd hl.2 (by decide))
    (fun _ hl => absurd hl.2 (by decide)) F).mono fun _ _ hc => hc.1.1
  eqEff h := absurd h (not_or.2 ⟨hE, hE'⟩)

theorem Graded.StoupRules.proof_wk_star {R : Bool → CRuleD16 → Prop} (H : Graded.StoupRules Sg 𝓔 Ax R) {μ : Mode}
    {l k : S.LTy} {L : LTyRD16 T.parts Γ l} {t : CTm9BA T Γ ξ l (.lab k)} {M : LTyRD16 T.parts Γ k}
    {F : CAssnD16 T Γ} (h : Graded.CDerOn Sg 𝓔 Ax R (.lab μ L t (M.star F))) (A : S.Ty) :
    Graded.CDerOn Sg 𝓔 Ax R (.lab μ (L.wk (A := A)) t.wk (M.wk.star F.wk)) := by
  have h' := H.wk h A
  rwa [LTyRD16.wk_star] at h'

theorem Graded.StoupRules.proof_wkG_star {R : Bool → CRuleD16 → Prop} (H : Graded.StoupRules Sg 𝓔 Ax R) {μ : Mode}
    {l k : S.LTy} {L : LTyRD16 T.parts Γ l} {t : CTm9BA T Γ ξ l (.lab k)} {M : LTyRD16 T.parts Γ k}
    {F : CAssnD16 T Γ} (h : Graded.CDerOn Sg 𝓔 Ax R (.lab μ L t (M.star F))) (A : S.Ty) :
    Graded.CDerOn Sg 𝓔 Ax R (.lab μ (L.wk (A := A)) t.wkG (M.wk.star F.wk)) := by
  have h' := H.wkG h A
  rwa [LTyRD16.wk_star] at h'

theorem Graded.CDerOn.proof_stoupOK {R₁ R : Bool → CRuleD16 → Prop} (H : Graded.StoupRules Sg 𝓔 Ax R)
    (hsub : ∀ b c, R₁ b c → R b c)
    (hR : ∀ c, R₁ false c → c ≠ .thenReg ∧ c ≠ .thenLab ∧ c ≠ .roInv) {j : Graded.CJudg T 𝓔}
    (h : Graded.CDerOn Sg 𝓔 Ax R₁ j) : j.StoupOK Sg Ax R := by
  have g : ∀ c, c.isGen = true → R false c := H.gen
  induction h with
  | stoup _ μ => intro μ' l₀ L t F _ ht; exact ht
  | fst hc μ _ ih =>
    intro μ' l₀ L t F hμ ht; exact .fst (hsub _ _ hc) μ' (ih μ' l₀ L t F hμ ht)
  | snd hc μ _ ih =>
    intro μ' l₀ L t F hμ ht; exact .snd (hsub _ _ hc) μ' (ih μ' l₀ L t F hμ ht)
  | pair hc μ _ _ ih ih' =>
    intro μ' l₀ L t F hμ ht
    exact .pair (hsub _ _ hc) μ' (ih μ' l₀ L t F hμ ht) (ih' μ' l₀ L t F hμ ht)
  | top hc μ => intro μ' l₀ L t F _ _; exact .top (hsub _ _ hc) μ'
  | lam hc μ _ ih =>
    intro μ' l₀ L t F hμ ht
    exact .lam (hsub _ _ hc) μ' (ih μ' l₀ L.wk t.wk F.wk hμ (H.proof_wk_star ht _))
  | fix hc _ hb ih _ =>
    intro μ' l₀ L t F hμ ht
    obtain rfl := hμ.eq_part
    exact .fix (hsub _ _ hc) (ih .part l₀ L t F hμ ht) (H.frameLab (hb.mono hsub) F)
  | fixTotal hc ρ hρ hwf _ hb ih _ =>
    intro μ' l₀ L t F hμ ht
    have hb' := H.frameLab (hb.mono hsub) F.wk
    simp only [LTyRD16.star_prod, ← LTyRD16.wk_star, LTyRD16.lower_star_wk] at hb'
    cases μ' with
    | tot =>
      exact .subLab (g _ rfl) .tot
        (.fixTotal (hsub _ _ hc) ρ hρ hwf (ih .tot l₀ L t F hμ ht) hb') (SubDD16.ex_star F _)
    | part =>
      exact .subLab (g _ rfl) .part (.fix (H.part.1 (hsub _ _ hc)) (ih .part l₀ L t F hμ ht)
        (.exLab (g _ rfl) .part (.narrowLab (g _ rfl) .part (.forgetLab (g _ rfl) hb')
          (.prod (SubDD16.refl _) (SubDD16.ex_wk_lower ρ hρ _))))) (SubDD16.ex_star F _)
  | forgetLab _ _ ih =>
    intro μ' l₀ L t F hμ ht
    obtain rfl := hμ.eq_part
    exact ih .part l₀ L t F (Mode.Below.part _) ht
  | sletLab hc μ _ hq ih _ =>
    intro μ' l₀ L t F hμ ht
    exact .sletLab (hsub _ _ hc) μ' (ih μ' l₀ L t F hμ ht)
      (H.frameLab ((hq.mono hsub).toMode_lab (g _ rfl) hμ) F)
  | subLab hc μ _ hM ih =>
    intro μ' l₀ L t F hμ ht
    exact .subLab (hsub _ _ hc) μ' (ih μ' l₀ L t F hμ ht) (hM.star F)
  | narrowLab _ μ _ hL ih =>
    intro μ' l₀ L t F hμ ht
    exact ih μ' l₀ L t F hμ (.subLab (g _ rfl) μ' ht (hL.star F))
  | meet hc μ _ _ ih ih' =>
    intro μ' l₀ L t F hμ ht
    exact .subLab (g _ rfl) μ'
      (.meet (hsub _ _ hc) μ' (ih μ' l₀ L t F hμ ht) (ih' μ' l₀ L t F hμ ht))
      (SubDD16.meet_star F _ _)
  | frameLab _ μ _ F₀ ih =>
    intro μ' l₀ L t F hμ ht
    rw [LTyRD16.star_assoc] at ht ⊢
    exact ih μ' l₀ L t (F₀.star F) hμ ht
  | exLab hc μ _ ih =>
    intro μ' l₀ L t F hμ ht
    have h := ih μ' l₀ L.wk t.wkG F.wk hμ (H.proof_wkG_star ht _)
    rw [← CTm9BA.ssubst_wkG] at h
    exact .subLab (g _ rfl) μ' (.exLab (hsub _ _ hc) μ' h) (SubDD16.ex_star F _)
  | app hc μ _ v hφ ih =>
    intro μ' l₀ L t F hμ ht
    exact .app (hsub _ _ hc) μ' (ih μ' l₀ L t F hμ ht) v hφ
  | let_ hc μ _ ih =>
    intro μ' l₀ L t F hμ ht
    exact .let_ (hsub _ _ hc) μ' (.conseq (g _ rfl) μ'
      (ih μ' l₀ L.wk t.wk F.wk hμ (H.proof_wk_star ht _)) (AssnD16.pure_wk (AssnD16.isPure_eqTop _)))
  | letpair hc μ _ ih =>
    intro μ' l₀ L t F hμ ht
    exact .letpair (hsub _ _ hc) μ' (.conseq (g _ rfl) μ' (ih μ' l₀ L.wk.wk t.wk.wk F.wk.wk hμ
      (H.proof_wk_star (H.proof_wk_star ht _) _)) (AssnD16.pure_wk₂ (AssnD16.isPure_pairTop _)))
  | case hc μ _ _ ih ih' =>
    intro μ' l₀ L t F hμ ht
    exact .case (hsub _ _ hc) μ'
      (.conseq (g _ rfl) μ' (ih μ' l₀ L.wk t.wk F.wk hμ (H.proof_wk_star ht _))
        (AssnD16.pure_wk (AssnD16.isPure_inlTop _)))
      (.conseq (g _ rfl) μ' (ih' μ' l₀ L.wk t.wk F.wk hμ (H.proof_wk_star ht _))
        (AssnD16.pure_wk (AssnD16.isPure_inrTop _)))
  | abort hc μ v => intro μ' l₀ L t F _ _; exact .abort (hsub _ _ hc) μ' v
  | sletReg hc μ _ hq ih _ =>
    intro μ' l₀ L t F hμ ht
    exact .sletReg (hsub _ _ hc) μ' (ih μ' l₀ L t F hμ ht)
      (H.frameReg ((hq.mono hsub).toMode_reg (g _ rfl) hμ) F)
  | conseq hc μ _ hP ih =>
    intro μ' l₀ L t F hμ ht
    exact .conseq (hsub _ _ hc) μ' (ih μ' l₀ L t F hμ ht) (AssnD16.star_mono_left hP F)
  | narrowReg _ μ _ hL ih =>
    intro μ' l₀ L t F hμ ht
    exact ih μ' l₀ L t F hμ (.subLab (g _ rfl) μ' ht (hL.star F))
  | or hc μ _ _ ih ih' =>
    intro μ' l₀ L t F hμ ht
    exact .conseq (g _ rfl) μ'
      (.or (hsub _ _ hc) μ' (ih μ' l₀ L t F hμ ht) (ih' μ' l₀ L t F hμ ht)) AssnD16.or_star
  | bot hc μ =>
    intro μ' l₀ L t F _ _; exact .conseq (g _ rfl) μ' (.bot (hsub _ _ hc) μ') AssnD16.bot_star
  | frameReg _ μ _ F₀ ih =>
    intro μ' l₀ L t F hμ ht
    rw [LTyRD16.star_assoc] at ht
    exact .conseq (g _ rfl) μ' (ih μ' l₀ L t (F₀.star F) hμ ht) AssnD16.star_assoc_mp
  | exReg hc μ _ ih =>
    intro μ' l₀ L t F hμ ht
    have h := ih μ' l₀ L.wk t.wkG F.wk hμ (H.proof_wkG_star ht _)
    rw [← CTm9BA.ssubst_wkG] at h
    exact .conseq (g _ rfl) μ' (.exReg (hsub _ _ hc) μ' h) AssnD16.ex_star_wk
  | forgetReg _ _ ih =>
    intro μ' l₀ L t F hμ ht
    obtain rfl := hμ.eq_part
    exact ih .part l₀ L t F (Mode.Below.part _) ht
  | op hc μ v e _ ih =>
    intro μ' l₀ L t F hμ ht
    exact .conseq (g _ rfl) μ' (.op (hsub _ _ hc) μ' v e (.conseq (g _ rfl) μ'
      (ih μ' l₀ L.wk t.wk F.wk hμ (H.proof_wk_star ht _)) AssnD16.star_assoc_wk)) AssnD16.star_assoc_mp
  | opFresh hc μ v e hf _ ih =>
    intro μ' l₀ L t F hμ ht
    exact .conseq (g _ rfl) μ' (.opFresh (hsub _ _ hc) μ' v e hf (.conseq (g _ rfl) μ'
      (ih μ' l₀ L.wk t.wk F.wk hμ (H.proof_wk_star ht _)) (AssnD16.pure_assoc_wk AssnD16.isPure_fresh)))
      AssnD16.star_assoc_mp
  | observe hc μ e hf _ ih =>
    intro μ' l₀ L t F hμ ht
    exact .conseq (g _ rfl) μ' (.observe (hsub _ _ hc) μ' e
      (fun γ hne => hf γ (AssnD16.nonempty_of_star_frame hne))
      (.conseq (g _ rfl) μ' (ih μ' l₀ L.wk t.wkG F.wk hμ (H.proof_wkG_star ht _))
        (AssnD16.pure_assoc_wk' (AssnD16.isPure_eqTop _)))) AssnD16.star_assoc_mp
  | fork hc hΦ hent hP hch _ _ ih =>
    intro μ' l₀ L t F hμ ht
    obtain rfl := hμ.eq_part
    exact .conseq (g _ rfl) .part (.fork (hsub _ _ hc) hΦ (hΦ.of_star_frame hent)
      (fun γ hne => hP γ (AssnD16.nonempty_of_star_frame hne)) (hch.mono hsub)
      (.conseq (g _ rfl) .part
        (ih .part l₀ L.wk t.wk F.wk hμ (H.proof_wk_star ht _)) AssnD16.star_assoc_wk))
      AssnD16.star_assoc_mp
  | forkTotal hc hΦ hent hP hH hch _ _ ih =>
    intro μ' l₀ L t F hμ ht
    have hr := ih μ' l₀ L.wk t.wk F.wk hμ (H.proof_wk_star ht _)
    cases μ' with
    | tot =>
      exact .conseq (g _ rfl) .tot (.forkTotal (hsub _ _ hc) hΦ (hΦ.of_star_frame hent)
        (fun γ hne => hP γ (AssnD16.nonempty_of_star_frame hne))
        (fun γ hne => hH γ (AssnD16.nonempty_of_star_frame hne)) (hch.mono hsub)
        (.conseq (g _ rfl) .tot hr AssnD16.star_assoc_wk)) AssnD16.star_assoc_mp
    | part =>
      -- the rule of the partial mode: its child may end with any lockset
      refine .conseq (g _ rfl) .part (.fork (H.part.2.1 (hsub _ _ hc)) hΦ
        (hΦ.of_star_frame hent) (fun γ hne => hP γ (AssnD16.nonempty_of_star_frame hne))
        (.narrowReg (g _ rfl) .part (.forgetReg (g _ rfl) (hch.mono hsub))
          (SubDD16.arr ?_ (Fx.le_refl _)))
        (.conseq (g _ rfl) .part hr AssnD16.star_assoc_wk)) AssnD16.star_assoc_mp
      exact Std.star_monoD16 (fun _ q hq => ⟨hq.1, by rw [hq.2]; exact Obs.noConfusion⟩)
        (Std.entails_reflD16 _)
  | join hc _ ih =>
    intro μ' l₀ L t F hμ ht
    obtain rfl := hμ.eq_part
    exact .conseq (g _ rfl) .part (.join (hsub _ _ hc)
      (.conseq (g _ rfl) .part (ih .part l₀ L t F hμ ht) AssnD16.star_assoc_mpr))
      AssnD16.star_assoc_mp
  | @joinTotal hc Γ ξ l M Q F₀ v r m O ε hb _ ih =>
    intro μ' l₀ L t F hμ ht
    have hr := Graded.CDerOn.conseq (g _ rfl) μ' (ih μ' l₀ L t F hμ ht) AssnD16.star_assoc_mpr
    cases μ' with
    | tot =>
      exact .conseq (g _ rfl) .tot (.joinTotal (hsub _ _ hc) hb hr) AssnD16.star_assoc_mp
    | part =>
      -- the rule of the partial mode, with the `obs` in the frame
      refine .conseq (g _ rfl) .part (.conseq (g _ rfl) .part
        (.join (H.part.2.2 (hsub _ _ hc)) (Q := Q) (F := (Ref.obsAD16 T Γ m O).star (F₀.star F))
          (.conseq (g _ rfl) .part hr (Std.entails_of_eqD16 ?_))) (Std.entails_of_eqD16 ?_))
        AssnD16.star_assoc_mp
      · ac_rfl
      · ac_rfl
  | detach hc μ he _ ih =>
    intro μ' l₀ L t F hμ ht
    exact .conseq (g _ rfl) μ' (.detach (hsub _ _ hc) μ' he (ih μ' l₀ L t F hμ ht))
      AssnD16.star_assoc_mp
  | newlock hc μ hR' hH _ ih =>
    intro μ' l₀ L t F hμ ht
    exact .conseq (g _ rfl) μ' (.newlock (hsub _ _ hc) μ'
      (fun γ hne => hR' γ (AssnD16.nonempty_of_star_frame hne))
      (fun h γ hne => hH (hμ h) γ (AssnD16.nonempty_of_star_frame hne)) (.conseq (g _ rfl) μ'
      (ih μ' l₀ L.wk t.wk F.wk hμ (H.proof_wk_star ht _)) AssnD16.star_assoc_wk))
      AssnD16.star_assoc_mp
  | acquire hc μ hb _ ih =>
    intro μ' l₀ L t F hμ ht
    exact .conseq (g _ rfl) μ' (.acquire (hsub _ _ hc) μ' (fun h => hb (hμ h))
      (.conseq (g _ rfl) μ' (ih μ' l₀ L t F hμ ht) AssnD16.star_assoc_mpr)) AssnD16.star_assoc_mp
  | acquire1 hc μ hb _ ih =>
    intro μ' l₀ L t F hμ ht
    exact .conseq (g _ rfl) μ' (.acquire1 (hsub _ _ hc) μ' (fun h => hb (hμ h))
      (.conseq (g _ rfl) μ' (ih μ' l₀ L t F hμ ht) AssnD16.star_assoc_mpr)) AssnD16.star_assoc_mp
  | release hc μ hH _ ih =>
    intro μ' l₀ L t F hμ ht
    exact .conseq (g _ rfl) μ' (.release (hsub _ _ hc) μ' (fun h => hH (hμ h))
      (.conseq (g _ rfl) μ' (ih μ' l₀ L t F hμ ht) AssnD16.star_assoc_mpr)) AssnD16.star_assoc_mp
  | destroy hc μ _ ih =>
    intro μ' l₀ L t F hμ ht
    exact .conseq (g _ rfl) μ' (.destroy (hsub _ _ hc) μ'
      (.conseq (g _ rfl) μ' (ih μ' l₀ L t F hμ ht) AssnD16.star_assoc_mpr)) AssnD16.star_assoc_mp
  | subEffectReg hc μ _ hle ih =>
    intro μ' l₀ L t F hμ ht
    exact .subEffectReg (hsub _ _ hc) μ' (ih μ' l₀ L t F hμ ht) (𝓔.le_frame F hle)
  | thenReg hc => exact absurd rfl (hR _ hc).1
  | thenLab hc => exact absurd rfl (hR _ hc).2.1
  | roInv hc => exact absurd rfl (hR _ hc).2.2
  | eqEffectReg hc μ h₁ h₂ h₃ ih _ ih' =>
    intro μ' l₀ L t F hμ ht
    have q := H.eqEff (Or.inl (hsub _ _ hc))
    have htp := ht.toMode_lab (g _ rfl) (Mode.Below.part _)
    have e₁ := ih .part l₀ L t F (Mode.Below.part _) htp
    have e₂ := ih' .part l₀ L t F (Mode.Below.part _) htp
    have s₁ := Graded.CDerOn.sletReg (q _ rfl) .part htp
      (H.frameReg ((h₁.mono hsub).toMode_reg (g _ rfl) (Mode.Below.part _)) F)
    have s₂ := Graded.CDerOn.sletReg (q _ rfl) .part htp (H.frameReg (h₃.mono hsub) F)
    exact .eqEffectReg (hsub _ _ hc) μ' (ih μ' l₀ L t F hμ ht)
      (.transReg (q _ rfl) (.symmReg (q _ rfl) (.stoupBetaReg (q _ rfl) s₁ e₁))
        (.transReg (q _ rfl) (.congSletReg (q _ rfl) (.reflLab (q _ rfl) htp)
          (.eqFrameReg (q _ rfl) (h₂.mono hsub) F)) (.stoupBetaReg (q _ rfl) s₂ e₂)))
      e₂
  | eqEffectLab hc μ h₁ hM h₂ h₃ ih _ ih' =>
    intro μ' l₀ L t F hμ ht
    have q := H.eqEff (Or.inr (hsub _ _ hc))
    have htp := ht.toMode_lab (g _ rfl) (Mode.Below.part _)
    have e₁ := ih .part l₀ L t F (Mode.Below.part _) htp
    have e₂ := ih' .part l₀ L t F (Mode.Below.part _) htp
    have s₁ := Graded.CDerOn.sletLab (q _ rfl) .part htp
      (H.frameLab ((h₁.mono hsub).toMode_lab (g _ rfl) (Mode.Below.part _)) F)
    have s₂ := Graded.CDerOn.sletLab (q _ rfl) .part htp (H.frameLab (h₃.mono hsub) F)
    have hM' := LTyRD16.star_set_eq hM F
    exact .eqEffectLab (hsub _ _ hc) μ' (ih μ' l₀ L t F hμ ht) hM'
      (.transLab (q _ rfl) (.effLab (q _ rfl) (.symmLab (q _ rfl) (.stoupBetaLab (q _ rfl) s₁ e₁))
          rfl hM')
        (.transLab (q _ rfl) (.congSletLab (q _ rfl) (.reflLab (q _ rfl) htp)
          (.eqFrameLab (q _ rfl) (h₂.mono hsub) F)) (.stoupBetaLab (q _ rfl) s₂ e₂)))
      e₂
  | _ => trivial

section Statements

variable {R₁ R : Bool → CRuleD16 → Prop} {μ μ' : Mode} {l₀ l k : S.LTy}
  {L : LTyRD16 T.parts Γ l₀} {M : LTyRD16 T.parts Γ l} {t : CTm9BA T Γ ξ l₀ (.lab l)}

section On

variable (H : Graded.StoupRules Sg 𝓔 Ax R) (hsub : ∀ b c, R₁ b c → R b c)
  (hR : ∀ c, R₁ false c → c ≠ .thenReg ∧ c ≠ .thenLab ∧ c ≠ .roInv)

include H hsub hR

theorem Graded.CDerOn.proof_ssubstOn_frame_reg {r : CTm9BA T Γ ξ l .reg} {P : CAssnD16 T Γ} {ε : 𝓔.E Γ}
    (hr : Graded.CDerOn Sg 𝓔 Ax R₁ (.reg μ M r P ε)) (hμ : Mode.Below μ' μ) (F : CAssnD16 T Γ)
    (ht : Graded.CDerOn Sg 𝓔 Ax R (.lab μ' L t (M.star F))) :
    Graded.CDerOn Sg 𝓔 Ax R (.reg μ' L (r.ssubst t) (P.star F) ε) :=
  hr.proof_stoupOK H hsub hR μ' l₀ L t F hμ ht

theorem Graded.CDerOn.proof_ssubstOn_frame_lab {s : CTm9BA T Γ ξ l (.lab k)} {K : LTyRD16 T.parts Γ k}
    (hs : Graded.CDerOn Sg 𝓔 Ax R₁ (.lab μ M s K)) (hμ : Mode.Below μ' μ) (F : CAssnD16 T Γ)
    (ht : Graded.CDerOn Sg 𝓔 Ax R (.lab μ' L t (M.star F))) :
    Graded.CDerOn Sg 𝓔 Ax R (.lab μ' L (s.ssubst t) (K.star F)) :=
  hs.proof_stoupOK H hsub hR μ' l₀ L t F hμ ht

theorem Graded.CDerOn.proof_ssubstOn_reg {r : CTm9BA T Γ ξ l .reg} {P : CAssnD16 T Γ} {ε : 𝓔.E Γ}
    (hr : Graded.CDerOn Sg 𝓔 Ax R₁ (.reg μ M r P ε)) (hμ : Mode.Below μ' μ)
    (ht : Graded.CDerOn Sg 𝓔 Ax R (.lab μ' L t M)) : Graded.CDerOn Sg 𝓔 Ax R (.reg μ' L (r.ssubst t) P ε) :=
  .conseq (H.gen _ rfl) μ' (hr.proof_ssubstOn_frame_reg H hsub hR hμ AssnD16.emp
      (.subLab (H.gen _ rfl) μ' ht (SubDD16.star_emp M)))
    (Std.entails_of_eqD16 (Std.star_empD16 P).symm)

theorem Graded.CDerOn.proof_ssubstOn_lab {s : CTm9BA T Γ ξ l (.lab k)} {K : LTyRD16 T.parts Γ k}
    (hs : Graded.CDerOn Sg 𝓔 Ax R₁ (.lab μ M s K)) (hμ : Mode.Below μ' μ)
    (ht : Graded.CDerOn Sg 𝓔 Ax R (.lab μ' L t M)) : Graded.CDerOn Sg 𝓔 Ax R (.lab μ' L (s.ssubst t) K) :=
  .subLab (H.gen _ rfl) μ' (hs.proof_ssubstOn_frame_lab H hsub hR hμ AssnD16.emp
      (.subLab (H.gen _ rfl) μ' ht (SubDD16.star_emp M)))
    (SubDD16.emp_star K)

end On

variable (hlaw : Graded.CLaw.SubstClosed 𝓔 Ax)
  (hR : ∀ c, R false c → c ≠ .thenReg ∧ c ≠ .thenLab ∧ c ≠ .roInv)

include hlaw hR

theorem Graded.CDerOn.proof_ssubst_reg {r : CTm9BA T Γ ξ l .reg} {P : CAssnD16 T Γ} {ε : 𝓔.E Γ}
    (hr : Graded.CDerOn Sg 𝓔 Ax R (.reg μ M r P ε)) (hμ : Mode.Below μ' μ)
    (ht : Graded.CDer Sg 𝓔 Ax (.lab μ' L t M)) : Graded.CDer Sg 𝓔 Ax (.reg μ' L (r.ssubst t) P ε) :=
  (hr.proof_ssubstOn_reg (.proof_all hlaw) (fun _ _ _ => trivial) hR hμ ht.toOn).toCDer

theorem Graded.CDerOn.proof_ssubst_lab {s : CTm9BA T Γ ξ l (.lab k)} {K : LTyRD16 T.parts Γ k}
    (hs : Graded.CDerOn Sg 𝓔 Ax R (.lab μ M s K)) (hμ : Mode.Below μ' μ)
    (ht : Graded.CDer Sg 𝓔 Ax (.lab μ' L t M)) : Graded.CDer Sg 𝓔 Ax (.lab μ' L (s.ssubst t) K) :=
  (hs.proof_ssubstOn_lab (.proof_all hlaw) (fun _ _ _ => trivial) hR hμ ht.toOn).toCDer

theorem Graded.CDerOn.proof_ssubst_eqReg {b : Bool} {t' : CTm9BA T Γ ξ l₀ (.lab l)} {r r' : CTm9BA T Γ ξ l .reg}
    {P : CAssnD16 T Γ} {ε ε' : 𝓔.E Γ} (ht : Graded.CDer Sg 𝓔 Ax (.lab .part L t M))
    (ht' : Graded.CDer Sg 𝓔 Ax (.lab .part L t' M)) (hr : Graded.CDerOn Sg 𝓔 Ax R (.reg .part M r P ε))
    (hr' : Graded.CDerOn Sg 𝓔 Ax R (.reg .part M r' P ε')) (et : Graded.CDer Sg 𝓔 Ax (.eqLab b L t t' M))
    (er : Graded.CDer Sg 𝓔 Ax (.eqReg b M r r' P)) :
    Graded.CDer Sg 𝓔 Ax (.eqReg b L (r.ssubst t) (r'.ssubst t') P) :=
  .transReg (.symmReg (.stoupBetaReg (.sletReg .part ht hr.toCDer)
      (hr.proof_ssubst_reg hlaw hR (Mode.Below.refl _) ht)))
    (.transReg (.congSletReg et er) (.stoupBetaReg (.sletReg .part ht' hr'.toCDer)
      (hr'.proof_ssubst_reg hlaw hR (Mode.Below.refl _) ht')))

theorem Graded.CDerOn.proof_ssubst_eqLab {b : Bool} {t' : CTm9BA T Γ ξ l₀ (.lab l)} {s s' : CTm9BA T Γ ξ l (.lab k)}
    {K : LTyRD16 T.parts Γ k} (ht : Graded.CDer Sg 𝓔 Ax (.lab .part L t M))
    (ht' : Graded.CDer Sg 𝓔 Ax (.lab .part L t' M)) (hs : Graded.CDerOn Sg 𝓔 Ax R (.lab .part M s K))
    (hs' : Graded.CDerOn Sg 𝓔 Ax R (.lab .part M s' K)) (et : Graded.CDer Sg 𝓔 Ax (.eqLab b L t t' M))
    (es : Graded.CDer Sg 𝓔 Ax (.eqLab b M s s' K)) :
    Graded.CDer Sg 𝓔 Ax (.eqLab b L (s.ssubst t) (s'.ssubst t') K) :=
  .transLab (.symmLab (.stoupBetaLab (.sletLab .part ht hs.toCDer)
      (hs.proof_ssubst_lab hlaw hR (Mode.Below.refl _) ht)))
    (.transLab (.congSletLab et es) (.stoupBetaLab (.sletLab .part ht' hs'.toCDer)
      (hs'.proof_ssubst_lab hlaw hR (Mode.Below.refl _) ht')))

end Statements

end Ref

end SSA
