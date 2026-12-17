module

public import Silmaril.SSA.KrishnaswamiRoTot.Generic.Calculus.Conc.MetaStoup.Defs

/-!
Neel Krishnaswami, *ssa-v2*, `lean/SSA/Generic/Calculus/Conc/MetaStoup.lean`
at `029ee33c7f2a022ced9aab709519aa7b191b8c63`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.V029ee33c

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {T : ThrModel I 𝒩} {𝓔 : CEffAlg T} {𝒪 : Specified.Ref.OpSpecs T} {Ax : CAx T}
  {Γ : Ctx S} {ξ : Comp Γ}

theorem StoupRules.proof_all (hlaw : Vff77e904.Ref.CLaw.SubstClosed 𝓔 Ax) :
    StoupRules 𝒪 𝓔 Ax (fun _ _ => True) where
  gen _ _ := trivial
  part := ⟨fun _ => trivial, fun _ => trivial, fun _ => trivial⟩
  wk h A := (h.toCDer.wk_lab hlaw A).toOn
  wkG h A := (h.toCDer.wkG_lab hlaw A).toOn
  frameLab h F := .frameLab trivial _ h F
  frameReg h F := .frameReg trivial _ h F
  eqEff _ _ _ _ := ⟨trivial, trivial⟩

theorem StoupRules.proof_of_noEqEffect {R : Bool → CRule → Prop} (hS : ∀ c, c.isGen = true → R false c)
    (hP : CRule.HasPart R) (hE : ∀ b, ¬ R b .eqEffectReg) (hE' : ∀ b, ¬ R b .eqEffectLab) :
    StoupRules 𝒪 𝓔 Ax R where
  gen := hS
  part := hP
  wk h A := h.wk_typing (hS _ rfl) hE hE' trivial A
  wkG h A := h.wkG_typing (hS _ rfl) hE hE' trivial A
  frameLab h F := ((h.typing hE hE' trivial).frame_lab (fun _ hl => absurd hl.2 (by decide))
    (fun _ hl => absurd hl.2 (by decide)) F).mono fun _ _ hc => hc.1.1
  frameReg h F := ((h.typing hE hE' trivial).frame_reg (fun _ hl => absurd hl.2 (by decide))
    (fun _ hl => absurd hl.2 (by decide)) F).mono fun _ _ hc => hc.1.1
  eqEff b h := absurd h (not_or.2 ⟨hE b, hE' b⟩)

theorem StoupRules.proof_wk_star {R : Bool → CRule → Prop} (H : StoupRules 𝒪 𝓔 Ax R) {μ : Mode}
    {l k : S.LTy} {L : LTyR T.parts Γ l} {t : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k}
    {F : CAssn T Γ} (h : CDerOn 𝒪 𝓔 Ax R (.lab μ L t (M.star F))) (A : S.Ty) :
    CDerOn 𝒪 𝓔 Ax R (.lab μ (L.wk (A := A)) t.wk (M.wk.star F.wk)) := by
  have h' := H.wk h A
  rwa [LTyR.wk_star] at h'

theorem StoupRules.proof_wkG_star {R : Bool → CRule → Prop} (H : StoupRules 𝒪 𝓔 Ax R) {μ : Mode}
    {l k : S.LTy} {L : LTyR T.parts Γ l} {t : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k}
    {F : CAssn T Γ} (h : CDerOn 𝒪 𝓔 Ax R (.lab μ L t (M.star F))) (A : S.Ty) :
    CDerOn 𝒪 𝓔 Ax R (.lab μ (L.wk (A := A)) t.wkG (M.wk.star F.wk)) := by
  have h' := H.wkG h A
  rwa [LTyR.wk_star] at h'

theorem CDerOn.proof_stoupOK {R₁ R : Bool → CRule → Prop} (H : StoupRules 𝒪 𝓔 Ax R)
    (hsub : ∀ b c, R₁ b c → R b c)
    (hR : ∀ c, R₁ false c → c ≠ .thenReg ∧ c ≠ .thenLab ∧ c ≠ .roInv ∧
      c ≠ .roInvTot) {j : CJudg T 𝓔}
    (h : CDerOn 𝒪 𝓔 Ax R₁ j) : CJudg.StoupOK 𝒪 Ax R j := by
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
    simp only [LTyR.star_prod, ← LTyR.wk_star, LTyR.lower_star_wk] at hb'
    cases μ' with
    | tot =>
      exact .subLab (g _ rfl) .tot
        (.fixTotal (hsub _ _ hc) ρ hρ hwf (ih .tot l₀ L t F hμ ht) hb') (SubD.ex_star F _)
    | part =>
      exact .subLab (g _ rfl) .part (.fix (H.part.1 (hsub _ _ hc)) (ih .part l₀ L t F hμ ht)
        (.exLab (g _ rfl) .part (.narrowLab (g _ rfl) .part (.forgetLab (g _ rfl) hb')
          (.prod (SubD.refl _) (SubD.ex_wk_lower ρ hρ _))))) (SubD.ex_star F _)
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
      (SubD.meet_star F _ _)
  | frameLab _ μ _ F₀ ih =>
    intro μ' l₀ L t F hμ ht
    rw [LTyR.star_assoc] at ht ⊢
    exact ih μ' l₀ L t (F₀.star F) hμ ht
  | exLab hc μ _ ih =>
    intro μ' l₀ L t F hμ ht
    have h := ih μ' l₀ L.wk t.wkG F.wk hμ (H.proof_wkG_star ht _)
    rw [← CTm.ssubst_wkG] at h
    exact .subLab (g _ rfl) μ' (.exLab (hsub _ _ hc) μ' h) (SubD.ex_star F _)
  | app hc μ _ v hφ ih =>
    intro μ' l₀ L t F hμ ht
    exact .app (hsub _ _ hc) μ' (ih μ' l₀ L t F hμ ht) v hφ
  | let_ hc μ _ ih =>
    intro μ' l₀ L t F hμ ht
    exact .let_ (hsub _ _ hc) μ' (.conseq (g _ rfl) μ'
      (ih μ' l₀ L.wk t.wk F.wk hμ (H.proof_wk_star ht _)) (Assn.pure_wk (Assn.isPure_eqTop _)))
  | letpair hc μ _ ih =>
    intro μ' l₀ L t F hμ ht
    exact .letpair (hsub _ _ hc) μ' (.conseq (g _ rfl) μ' (ih μ' l₀ L.wk.wk t.wk.wk F.wk.wk hμ
      (H.proof_wk_star (H.proof_wk_star ht _) _)) (Assn.pure_wk₂ (Assn.isPure_pairTop _)))
  | case hc μ _ _ ih ih' =>
    intro μ' l₀ L t F hμ ht
    exact .case (hsub _ _ hc) μ'
      (.conseq (g _ rfl) μ' (ih μ' l₀ L.wk t.wk F.wk hμ (H.proof_wk_star ht _))
        (Assn.pure_wk (Assn.isPure_inlTop _)))
      (.conseq (g _ rfl) μ' (ih' μ' l₀ L.wk t.wk F.wk hμ (H.proof_wk_star ht _))
        (Assn.pure_wk (Assn.isPure_inrTop _)))
  | abort hc μ v => intro μ' l₀ L t F _ _; exact .abort (hsub _ _ hc) μ' v
  | sletReg hc μ _ hq ih _ =>
    intro μ' l₀ L t F hμ ht
    exact .sletReg (hsub _ _ hc) μ' (ih μ' l₀ L t F hμ ht)
      (H.frameReg ((hq.mono hsub).toMode_reg (g _ rfl) hμ) F)
  | conseq hc μ _ hP ih =>
    intro μ' l₀ L t F hμ ht
    exact .conseq (hsub _ _ hc) μ' (ih μ' l₀ L t F hμ ht) (Assn.star_mono_left hP F)
  | narrowReg _ μ _ hL ih =>
    intro μ' l₀ L t F hμ ht
    exact ih μ' l₀ L t F hμ (.subLab (g _ rfl) μ' ht (hL.star F))
  | or hc μ _ _ ih ih' =>
    intro μ' l₀ L t F hμ ht
    exact .conseq (g _ rfl) μ'
      (.or (hsub _ _ hc) μ' (ih μ' l₀ L t F hμ ht) (ih' μ' l₀ L t F hμ ht)) Assn.or_star
  | bot hc μ =>
    intro μ' l₀ L t F _ _; exact .conseq (g _ rfl) μ' (.bot (hsub _ _ hc) μ') Assn.bot_star
  | frameReg _ μ _ F₀ ih =>
    intro μ' l₀ L t F hμ ht
    rw [LTyR.star_assoc] at ht
    exact .conseq (g _ rfl) μ' (ih μ' l₀ L t (F₀.star F) hμ ht) Assn.star_assoc_mp
  | exReg hc μ _ ih =>
    intro μ' l₀ L t F hμ ht
    have h := ih μ' l₀ L.wk t.wkG F.wk hμ (H.proof_wkG_star ht _)
    rw [← CTm.ssubst_wkG] at h
    exact .conseq (g _ rfl) μ' (.exReg (hsub _ _ hc) μ' h) Assn.ex_star_wk
  | forgetReg _ _ ih =>
    intro μ' l₀ L t F hμ ht
    obtain rfl := hμ.eq_part
    exact ih .part l₀ L t F (Mode.Below.part _) ht
  | op hc μ a v e hside hex _ ih =>
    intro μ' l₀ L t F hμ ht
    exact .conseq (g _ rfl) μ' (.op (hsub _ _ hc) μ' a v e hside (hex.frame F)
      (.conseq (g _ rfl) μ' (ih μ' l₀ L.wk t.wk F.wk hμ (H.proof_wk_star ht _)) Assn.star_assoc_mpr))
      Assn.star_assoc_mp
  | opFresh hc μ a v e hf hside hex _ ih =>
    intro μ' l₀ L t F hμ ht
    exact .conseq (g _ rfl) μ' (.opFresh (hsub _ _ hc) μ' a v e hf hside (hex.frame F)
      (.conseq (g _ rfl) μ' (ih μ' l₀ L.wk t.wk F.wk hμ (H.proof_wk_star ht _))
        (Assn.pure_assoc Assn.isPure_fresh))) Assn.star_assoc_mp
  | observe hc μ e hf ho _ ih =>
    intro μ' l₀ L t F hμ ht
    exact .conseq (g _ rfl) μ' (.observe (hsub _ _ hc) μ' e
      (fun γ hne => hf γ (Assn.nonempty_of_star_frame hne))
      (fun γ hne => ho γ (Assn.nonempty_of_star_frame hne))
      (.conseq (g _ rfl) μ' (ih μ' l₀ L.wk t.wkG F.wk hμ (H.proof_wkG_star ht _))
        (Assn.pure_assoc_wk' (Assn.isPure_eqTop _)))) Assn.star_assoc_mp
  | fork hc hΦ hent hP hch _ _ ih =>
    intro μ' l₀ L t F hμ ht
    obtain rfl := hμ.eq_part
    exact .conseq (g _ rfl) .part (.fork (hsub _ _ hc) hΦ (hΦ.of_star_frame hent)
      (fun γ hne => hP γ (Assn.nonempty_of_star_frame hne)) (hch.mono hsub)
      (.conseq (g _ rfl) .part
        (ih .part l₀ L.wk t.wk F.wk hμ (H.proof_wk_star ht _)) Assn.star_assoc_wk))
      Assn.star_assoc_mp
  | forkTotal hc hΦ hent hP hH hch _ _ ih =>
    intro μ' l₀ L t F hμ ht
    have hr := ih μ' l₀ L.wk t.wk F.wk hμ (H.proof_wk_star ht _)
    cases μ' with
    | tot =>
      exact .conseq (g _ rfl) .tot (.forkTotal (hsub _ _ hc) hΦ (hΦ.of_star_frame hent)
        (fun γ hne => hP γ (Assn.nonempty_of_star_frame hne))
        (fun γ hne => hH γ (Assn.nonempty_of_star_frame hne)) (hch.mono hsub)
        (.conseq (g _ rfl) .tot hr Assn.star_assoc_wk)) Assn.star_assoc_mp
    | part =>
      refine .conseq (g _ rfl) .part (.fork (H.part.2.1 (hsub _ _ hc)) hΦ
        (hΦ.of_star_frame hent) (fun γ hne => hP γ (Assn.nonempty_of_star_frame hne))
        (.narrowReg (g _ rfl) .part (.forgetReg (g _ rfl) (hch.mono hsub))
          (SubD.arr ?_ (Fx.le_refl _)))
        (.conseq (g _ rfl) .part hr Assn.star_assoc_wk)) Assn.star_assoc_mp
      exact Designated.Ref.star_mono (fun _ q hq => ⟨hq.1, by rw [hq.2]; exact Obs.noConfusion⟩)
        (Designated.Ref.entails_refl _)
  | join hc _ ih =>
    intro μ' l₀ L t F hμ ht
    obtain rfl := hμ.eq_part
    exact .conseq (g _ rfl) .part (.join (hsub _ _ hc)
      (.conseq (g _ rfl) .part (ih .part l₀ L t F hμ ht) Assn.star_assoc_mpr))
      Assn.star_assoc_mp
  | @joinTotal hc Γ ξ l M Q F₀ v r m O ε hb _ ih =>
    intro μ' l₀ L t F hμ ht
    have hr := CDerOn.conseq (g _ rfl) μ' (ih μ' l₀ L t F hμ ht) Assn.star_assoc_mpr
    cases μ' with
    | tot =>
      exact .conseq (g _ rfl) .tot (.joinTotal (hsub _ _ hc) hb hr) Assn.star_assoc_mp
    | part =>
      refine .conseq (g _ rfl) .part (.conseq (g _ rfl) .part
        (.join (H.part.2.2 (hsub _ _ hc)) (Q := Q) (F := (Designated.Ref.obsA T Γ m O).star (F₀.star F))
          (.conseq (g _ rfl) .part hr (Designated.Ref.entails_of_eq ?_))) (Designated.Ref.entails_of_eq ?_))
        Assn.star_assoc_mp
      · ac_rfl
      · ac_rfl
  | detach hc μ he _ ih =>
    intro μ' l₀ L t F hμ ht
    exact .conseq (g _ rfl) μ' (.detach (hsub _ _ hc) μ' he (ih μ' l₀ L t F hμ ht))
      Assn.star_assoc_mp
  | newlock hc μ hR' hH _ ih =>
    intro μ' l₀ L t F hμ ht
    exact .conseq (g _ rfl) μ' (.newlock (hsub _ _ hc) μ'
      (fun γ hne => hR' γ (Assn.nonempty_of_star_frame hne))
      (fun h γ hne => hH (hμ h) γ (Assn.nonempty_of_star_frame hne)) (.conseq (g _ rfl) μ'
      (ih μ' l₀ L.wk t.wk F.wk hμ (H.proof_wk_star ht _)) Assn.star_assoc_wk))
      Assn.star_assoc_mp
  | acquire hc μ hb _ ih =>
    intro μ' l₀ L t F hμ ht
    exact .conseq (g _ rfl) μ' (.acquire (hsub _ _ hc) μ' (fun h => hb (hμ h))
      (.conseq (g _ rfl) μ' (ih μ' l₀ L t F hμ ht) Assn.star_assoc_mpr)) Assn.star_assoc_mp
  | acquire1 hc μ hb _ ih =>
    intro μ' l₀ L t F hμ ht
    exact .conseq (g _ rfl) μ' (.acquire1 (hsub _ _ hc) μ' (fun h => hb (hμ h))
      (.conseq (g _ rfl) μ' (ih μ' l₀ L t F hμ ht) Assn.star_assoc_mpr)) Assn.star_assoc_mp
  | release hc μ hH _ ih =>
    intro μ' l₀ L t F hμ ht
    exact .conseq (g _ rfl) μ' (.release (hsub _ _ hc) μ' (fun h => hH (hμ h))
      (.conseq (g _ rfl) μ' (ih μ' l₀ L t F hμ ht) Assn.star_assoc_mpr)) Assn.star_assoc_mp
  | destroy hc μ _ ih =>
    intro μ' l₀ L t F hμ ht
    exact .conseq (g _ rfl) μ' (.destroy (hsub _ _ hc) μ'
      (.conseq (g _ rfl) μ' (ih μ' l₀ L t F hμ ht) Assn.star_assoc_mpr)) Assn.star_assoc_mp
  | subEffectReg hc μ _ hle ih =>
    intro μ' l₀ L t F hμ ht
    exact .subEffectReg (hsub _ _ hc) μ' (ih μ' l₀ L t F hμ ht) (𝓔.le_frame F hle)
  | thenReg hc => exact absurd rfl (hR _ hc).1
  | thenLab hc => exact absurd rfl (hR _ hc).2.1
  | roInv hc => exact absurd rfl (hR _ hc).2.2.1
  | roInvTot hc => exact absurd rfl (hR _ hc).2.2.2
  | eqEffectReg hc μ h₁ h₂ h₃ ih _ ih' =>
    intro μ' l₀ L t F hμ ht
    have q₀ := fun c (h : CRule.isStoupEq c = true) => (H.eqEff _ (Or.inl (hsub _ _ hc)) c h).1
    have q := fun c (h : CRule.isStoupEq c = true) => (H.eqEff _ (Or.inl (hsub _ _ hc)) c h).2
    have htp := ht.toMode_lab (g _ rfl) (Mode.Below.part _)
    have e₁ := ih .part l₀ L t F (Mode.Below.part _) htp
    have e₂ := ih' .part l₀ L t F (Mode.Below.part _) htp
    have s₁ := CDerOn.sletReg (q₀ _ rfl) .part htp
      (H.frameReg ((h₁.mono hsub).toMode_reg (g _ rfl) (Mode.Below.part _)) F)
    have s₂ := CDerOn.sletReg (q₀ _ rfl) .part htp (H.frameReg (h₃.mono hsub) F)
    exact .eqEffectReg (hsub _ _ hc) μ' (ih μ' l₀ L t F hμ ht)
      (.transReg (q _ rfl) (.symmReg (q _ rfl) (.stoupBetaReg (q _ rfl) s₁ e₁))
        (.transReg (q _ rfl) (.congSletReg (q _ rfl) (.reflLab (q _ rfl) htp)
          (.eqFrameReg (q _ rfl) (h₂.mono hsub) F)) (.stoupBetaReg (q _ rfl) s₂ e₂)))
      e₂
  | eqEffectLab hc μ h₁ hM h₂ h₃ ih _ ih' =>
    intro μ' l₀ L t F hμ ht
    have q₀ := fun c (h : CRule.isStoupEq c = true) => (H.eqEff _ (Or.inr (hsub _ _ hc)) c h).1
    have q := fun c (h : CRule.isStoupEq c = true) => (H.eqEff _ (Or.inr (hsub _ _ hc)) c h).2
    have htp := ht.toMode_lab (g _ rfl) (Mode.Below.part _)
    have e₁ := ih .part l₀ L t F (Mode.Below.part _) htp
    have e₂ := ih' .part l₀ L t F (Mode.Below.part _) htp
    have s₁ := CDerOn.sletLab (q₀ _ rfl) .part htp
      (H.frameLab ((h₁.mono hsub).toMode_lab (g _ rfl) (Mode.Below.part _)) F)
    have s₂ := CDerOn.sletLab (q₀ _ rfl) .part htp (H.frameLab (h₃.mono hsub) F)
    have hM' := LTyR.star_set_eq hM F
    exact .eqEffectLab (hsub _ _ hc) μ' (ih μ' l₀ L t F hμ ht) hM'
      (.transLab (q _ rfl) (.effLab (q _ rfl) (.symmLab (q _ rfl) (.stoupBetaLab (q _ rfl) s₁ e₁))
          rfl hM')
        (.transLab (q _ rfl) (.congSletLab (q _ rfl) (.reflLab (q _ rfl) htp)
          (.eqFrameLab (q _ rfl) (h₂.mono hsub) F)) (.stoupBetaLab (q _ rfl) s₂ e₂)))
      e₂
  | _ => trivial

section Statements

variable {R₁ R : Bool → CRule → Prop} {μ μ' : Mode} {l₀ l k : S.LTy}
  {L : LTyR T.parts Γ l₀} {M : LTyR T.parts Γ l} {t : CTm T Γ ξ l₀ (.lab l)}

section On

variable (H : StoupRules 𝒪 𝓔 Ax R) (hsub : ∀ b c, R₁ b c → R b c)
  (hR : ∀ c, R₁ false c → c ≠ .thenReg ∧ c ≠ .thenLab ∧ c ≠ .roInv ∧
      c ≠ .roInvTot)

include H hsub hR

theorem CDerOn.proof_ssubstOn_frame_reg {r : CTm T Γ ξ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (hr : CDerOn 𝒪 𝓔 Ax R₁ (.reg μ M r P ε)) (hμ : Mode.Below μ' μ) (F : CAssn T Γ)
    (ht : CDerOn 𝒪 𝓔 Ax R (.lab μ' L t (M.star F))) :
    CDerOn 𝒪 𝓔 Ax R (.reg μ' L (r.ssubst t) (P.star F) ε) :=
  hr.proof_stoupOK H hsub hR μ' l₀ L t F hμ ht

theorem CDerOn.proof_ssubstOn_frame_lab {s : CTm T Γ ξ l (.lab k)} {K : LTyR T.parts Γ k}
    (hs : CDerOn 𝒪 𝓔 Ax R₁ (.lab μ M s K)) (hμ : Mode.Below μ' μ) (F : CAssn T Γ)
    (ht : CDerOn 𝒪 𝓔 Ax R (.lab μ' L t (M.star F))) :
    CDerOn 𝒪 𝓔 Ax R (.lab μ' L (s.ssubst t) (K.star F)) :=
  hs.proof_stoupOK H hsub hR μ' l₀ L t F hμ ht

theorem CDerOn.proof_ssubstOn_reg {r : CTm T Γ ξ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (hr : CDerOn 𝒪 𝓔 Ax R₁ (.reg μ M r P ε)) (hμ : Mode.Below μ' μ)
    (ht : CDerOn 𝒪 𝓔 Ax R (.lab μ' L t M)) : CDerOn 𝒪 𝓔 Ax R (.reg μ' L (r.ssubst t) P ε) :=
  .conseq (H.gen _ rfl) μ' (hr.proof_ssubstOn_frame_reg H hsub hR hμ Assn.emp
      (.subLab (H.gen _ rfl) μ' ht (SubD.star_emp M)))
    (Designated.Ref.entails_of_eq (Designated.Ref.star_emp P).symm)

theorem CDerOn.proof_ssubstOn_lab {s : CTm T Γ ξ l (.lab k)} {K : LTyR T.parts Γ k}
    (hs : CDerOn 𝒪 𝓔 Ax R₁ (.lab μ M s K)) (hμ : Mode.Below μ' μ)
    (ht : CDerOn 𝒪 𝓔 Ax R (.lab μ' L t M)) : CDerOn 𝒪 𝓔 Ax R (.lab μ' L (s.ssubst t) K) :=
  .subLab (H.gen _ rfl) μ' (hs.proof_ssubstOn_frame_lab H hsub hR hμ Assn.emp
      (.subLab (H.gen _ rfl) μ' ht (SubD.star_emp M)))
    (SubD.emp_star K)

end On

variable (hlaw : Vff77e904.Ref.CLaw.SubstClosed 𝓔 Ax)
  (hR : ∀ c, R false c → c ≠ .thenReg ∧ c ≠ .thenLab ∧ c ≠ .roInv ∧
      c ≠ .roInvTot)

include hlaw hR

theorem CDerOn.proof_ssubst_reg {r : CTm T Γ ξ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (hr : CDerOn 𝒪 𝓔 Ax R (.reg μ M r P ε)) (hμ : Mode.Below μ' μ)
    (ht : CDer 𝒪 𝓔 Ax (.lab μ' L t M)) : CDer 𝒪 𝓔 Ax (.reg μ' L (r.ssubst t) P ε) :=
  (hr.proof_ssubstOn_reg (.proof_all hlaw) (fun _ _ _ => trivial) hR hμ ht.toOn).toCDer

theorem CDerOn.proof_ssubst_lab {s : CTm T Γ ξ l (.lab k)} {K : LTyR T.parts Γ k}
    (hs : CDerOn 𝒪 𝓔 Ax R (.lab μ M s K)) (hμ : Mode.Below μ' μ)
    (ht : CDer 𝒪 𝓔 Ax (.lab μ' L t M)) : CDer 𝒪 𝓔 Ax (.lab μ' L (s.ssubst t) K) :=
  (hs.proof_ssubstOn_lab (.proof_all hlaw) (fun _ _ _ => trivial) hR hμ ht.toOn).toCDer

theorem CDerOn.proof_ssubst_eqReg {b : Bool} {t' : CTm T Γ ξ l₀ (.lab l)} {r r' : CTm T Γ ξ l .reg}
    {P : CAssn T Γ} {ε ε' : 𝓔.E Γ} (ht : CDer 𝒪 𝓔 Ax (.lab .part L t M))
    (ht' : CDer 𝒪 𝓔 Ax (.lab .part L t' M)) (hr : CDerOn 𝒪 𝓔 Ax R (.reg .part M r P ε))
    (hr' : CDerOn 𝒪 𝓔 Ax R (.reg .part M r' P ε')) (et : CDer 𝒪 𝓔 Ax (.eqLab b L t t' M))
    (er : CDer 𝒪 𝓔 Ax (.eqReg b M r r' P)) :
    CDer 𝒪 𝓔 Ax (.eqReg b L (r.ssubst t) (r'.ssubst t') P) :=
  .transReg (.symmReg (.stoupBetaReg (.sletReg .part ht hr.toCDer)
      (hr.proof_ssubst_reg hlaw hR (Mode.Below.refl _) ht)))
    (.transReg (.congSletReg et er) (.stoupBetaReg (.sletReg .part ht' hr'.toCDer)
      (hr'.proof_ssubst_reg hlaw hR (Mode.Below.refl _) ht')))

theorem CDerOn.proof_ssubst_eqLab {b : Bool} {t' : CTm T Γ ξ l₀ (.lab l)} {s s' : CTm T Γ ξ l (.lab k)}
    {K : LTyR T.parts Γ k} (ht : CDer 𝒪 𝓔 Ax (.lab .part L t M))
    (ht' : CDer 𝒪 𝓔 Ax (.lab .part L t' M)) (hs : CDerOn 𝒪 𝓔 Ax R (.lab .part M s K))
    (hs' : CDerOn 𝒪 𝓔 Ax R (.lab .part M s' K)) (et : CDer 𝒪 𝓔 Ax (.eqLab b L t t' M))
    (es : CDer 𝒪 𝓔 Ax (.eqLab b M s s' K)) :
    CDer 𝒪 𝓔 Ax (.eqLab b L (s.ssubst t) (s'.ssubst t') K) :=
  .transLab (.symmLab (.stoupBetaLab (.sletLab .part ht hs.toCDer)
      (hs.proof_ssubst_lab hlaw hR (Mode.Below.refl _) ht)))
    (.transLab (.congSletLab et es) (.stoupBetaLab (.sletLab .part ht' hs'.toCDer)
      (hs'.proof_ssubst_lab hlaw hR (Mode.Below.refl _) ht')))

end Statements

end Ref

end SSA.V029ee33c
