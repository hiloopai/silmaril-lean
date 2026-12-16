module

public import Silmaril.SSA.KrishnaswamiRevised.Conc.MetaStoup.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaStoup.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {𝓔 : CEffAlgRev T} {Sg : Specs I} {Ax : CAx T} {Γ : Ctx S}

theorem CDerOnRev.proof_stoupOK {R : CRuleRev → Prop} (hlaw : CLawRev.SubstClosed 𝓔 Ax)
    (hR : ∀ c, R c → c ≠ .thenReg ∧ c ≠ .thenLab ∧ c ≠ .roInv) {j : CJudgRev T 𝓔}
    (h : CDerOnRev Sg 𝓔 Ax R j) : j.StoupOK Sg Ax := by
  induction h with
  | stoup _ μ => intro μ' l₀ L t F _ ht; exact ht
  | fst _ μ _ ih => intro μ' l₀ L t F hμ ht; exact .fst μ' (ih μ' l₀ L t F hμ ht)
  | snd _ μ _ ih => intro μ' l₀ L t F hμ ht; exact .snd μ' (ih μ' l₀ L t F hμ ht)
  | pair _ μ _ _ ih ih' =>
    intro μ' l₀ L t F hμ ht
    exact .pair μ' (ih μ' l₀ L t F hμ ht) (ih' μ' l₀ L t F hμ ht)
  | top _ μ => intro μ' l₀ L t F _ _; exact .top μ'
  | lam _ μ _ ih =>
    intro μ' l₀ L t F hμ ht
    exact .lam μ' (ih μ' l₀ L.wk t.wk F.wk hμ (ht.wk_lab_star hlaw _))
  | fix _ _ hb ih _ =>
    intro μ' l₀ L t F hμ ht
    obtain rfl := hμ.eq_part
    exact .fix (ih .part l₀ L t F hμ ht) (.frameLab .part hb.toCDer F)
  | fixTotal _ ρ hρ hwf _ hb ih _ =>
    intro μ' l₀ L t F hμ ht
    have hb' := CDerRev.frameLab .tot hb.toCDer F.wk
    simp only [LTyR.star_prod, ← LTyR.wk_star, LTyR.lower_star_wk] at hb'
    cases μ' with
    | tot => exact .subLab .tot (.fixTotal ρ hρ hwf (ih .tot l₀ L t F hμ ht) hb') (SubDRev.ex_star F _)
    | part =>
      exact .subLab .part (.fix (ih .part l₀ L t F hμ ht) (.exLab .part
        (.narrowLab .part (.forgetLab hb') (.prod (SubDRev.refl _) (SubDRev.ex_wk_lower ρ hρ _)))))
        (SubDRev.ex_star F _)
  | forgetLab _ _ ih =>
    intro μ' l₀ L t F hμ ht
    obtain rfl := hμ.eq_part
    exact ih .part l₀ L t F (Mode.Below.part _) ht
  | sletLab _ μ _ hq ih _ =>
    intro μ' l₀ L t F hμ ht
    exact .sletLab μ' (ih μ' l₀ L t F hμ ht) (.frameLab μ' (hq.toCDer.toMode_lab hμ) F)
  | subLab _ μ _ hM ih =>
    intro μ' l₀ L t F hμ ht
    exact .subLab μ' (ih μ' l₀ L t F hμ ht) (hM.star F)
  | narrowLab _ μ _ hL ih =>
    intro μ' l₀ L t F hμ ht
    exact ih μ' l₀ L t F hμ (.subLab μ' ht (hL.star F))
  | meet _ μ _ _ ih ih' =>
    intro μ' l₀ L t F hμ ht
    exact .subLab μ' (.meet μ' (ih μ' l₀ L t F hμ ht) (ih' μ' l₀ L t F hμ ht))
      (SubDRev.meet_star F _ _)
  | frameLab _ μ _ F₀ ih =>
    intro μ' l₀ L t F hμ ht
    rw [LTyR.star_assoc] at ht ⊢
    exact ih μ' l₀ L t (F₀.star F) hμ ht
  | exLab _ μ _ ih =>
    intro μ' l₀ L t F hμ ht
    have h := ih μ' l₀ L.wk t.wk F.wk hμ (ht.wk_lab_star hlaw _)
    rw [← CTm.ssubst_wk] at h
    exact .subLab μ' (.exLab μ' h) (SubDRev.ex_star F _)
  | app _ μ _ v hφ ih =>
    intro μ' l₀ L t F hμ ht
    exact .app μ' (ih μ' l₀ L t F hμ ht) v hφ
  | let_ _ μ _ ih =>
    intro μ' l₀ L t F hμ ht
    exact .let_ μ' (.conseq μ' (ih μ' l₀ L.wk t.wk F.wk hμ (ht.wk_lab_star hlaw _))
      (Assn.pure_wk (Assn.isPure_eqTop _)))
  | letpair _ μ _ ih =>
    intro μ' l₀ L t F hμ ht
    exact .letpair μ' (.conseq μ' (ih μ' l₀ L.wk.wk t.wk.wk F.wk.wk hμ
      ((ht.wk_lab_star hlaw _).wk_lab_star hlaw _)) (Assn.pure_wk₂ (Assn.isPure_pairTop _)))
  | case _ μ _ _ ih ih' =>
    intro μ' l₀ L t F hμ ht
    exact .case μ'
      (.conseq μ' (ih μ' l₀ L.wk t.wk F.wk hμ (ht.wk_lab_star hlaw _))
        (Assn.pure_wk (Assn.isPure_inlTop _)))
      (.conseq μ' (ih' μ' l₀ L.wk t.wk F.wk hμ (ht.wk_lab_star hlaw _))
        (Assn.pure_wk (Assn.isPure_inrTop _)))
  | abort _ μ v => intro μ' l₀ L t F _ _; exact .abort μ' v
  | sletReg _ μ _ hq ih _ =>
    intro μ' l₀ L t F hμ ht
    exact .sletReg μ' (ih μ' l₀ L t F hμ ht) (.frameReg μ' (hq.toCDer.toMode_reg hμ) F)
  | conseq _ μ _ hP ih =>
    intro μ' l₀ L t F hμ ht
    exact .conseq μ' (ih μ' l₀ L t F hμ ht) (Assn.star_mono_left hP F)
  | narrowReg _ μ _ hL ih =>
    intro μ' l₀ L t F hμ ht
    exact ih μ' l₀ L t F hμ (.subLab μ' ht (hL.star F))
  | or _ μ _ _ ih ih' =>
    intro μ' l₀ L t F hμ ht
    exact .conseq μ' (.or μ' (ih μ' l₀ L t F hμ ht) (ih' μ' l₀ L t F hμ ht)) Assn.or_star
  | bot _ μ => intro μ' l₀ L t F _ _; exact .conseq μ' (.bot μ') Assn.bot_star
  | frameReg _ μ _ F₀ ih =>
    intro μ' l₀ L t F hμ ht
    rw [LTyR.star_assoc] at ht
    exact .conseq μ' (ih μ' l₀ L t (F₀.star F) hμ ht) Assn.star_assoc_mp
  | exReg _ μ _ ih =>
    intro μ' l₀ L t F hμ ht
    have h := ih μ' l₀ L.wk t.wk F.wk hμ (ht.wk_lab_star hlaw _)
    rw [← CTm.ssubst_wk] at h
    exact .conseq μ' (.exReg μ' h) Assn.ex_star_wk
  | forgetReg _ _ ih =>
    intro μ' l₀ L t F hμ ht
    obtain rfl := hμ.eq_part
    exact ih .part l₀ L t F (Mode.Below.part _) ht
  | op _ μ v e _ ih =>
    intro μ' l₀ L t F hμ ht
    exact .conseq μ' (.op μ' v e (.conseq μ' (ih μ' l₀ L.wk t.wk F.wk hμ (ht.wk_lab_star hlaw _))
      Assn.star_assoc_wk)) Assn.star_assoc_mp
  | opFresh _ μ v e hf _ ih =>
    intro μ' l₀ L t F hμ ht
    exact .conseq μ' (.opFresh μ' v e hf (.conseq μ' (ih μ' l₀ L.wk t.wk F.wk hμ
      (ht.wk_lab_star hlaw _)) (Assn.pure_assoc_wk Assn.isPure_fresh))) Assn.star_assoc_mp
  | inhale _ _ ih =>
    intro μ' l₀ L t F hμ ht
    obtain rfl := hμ.eq_part
    exact .inhale (.conseq .part (ih .part l₀ L.wk t.wk F.wk hμ (ht.wk_lab_star hlaw _))
      Assn.star_assoc_wk)
  | inhaleTotal _ hav _ ih =>
    intro μ' l₀ L t F hμ ht
    cases μ' with
    | tot =>
      exact .inhaleTotal hav (.conseq .tot (ih .tot l₀ L.wk t.wk F.wk hμ (ht.wk_lab_star hlaw _))
        Assn.star_assoc_wk)
    | part =>
      exact .inhale (.conseq .part (ih .part l₀ L.wk t.wk F.wk hμ (ht.wk_lab_star hlaw _))
        Assn.star_assoc_wk)
  | exhale _ μ e hd _ ih =>
    intro μ' l₀ L t F hμ ht
    exact .conseq μ' (.exhale μ' e hd (.conseq μ' (ih μ' l₀ L.wk t.wk F.wk hμ
      (ht.wk_lab_star hlaw _)) (Assn.pure_wk (Assn.isPure_eqTop _)))) Assn.star_assoc_mp
  | observe _ μ e hf _ ih =>
    intro μ' l₀ L t F hμ ht
    exact .conseq μ' (.observe μ' e hf (.conseq μ' (ih μ' l₀ L.wk t.wk F.wk hμ
      (ht.wk_lab_star hlaw _)) (Assn.pure_assoc_wk' (Assn.isPure_eqTop _)))) Assn.star_assoc_mp
  | new _ μ _ ih =>
    intro μ' l₀ L t F hμ ht
    exact .new μ' (.conseq μ' (ih μ' l₀ L.wk t.wk F.wk hμ (ht.wk_lab_star hlaw _))
      (Assn.pure_wk Assn.isPure_fresh))
  | fork _ hP hc _ _ ih =>
    intro μ' l₀ L t F hμ ht
    obtain rfl := hμ.eq_part
    exact .conseq .part (.fork hP hc.toCDer (.conseq .part
      (ih .part l₀ L.wk t.wk F.wk hμ (ht.wk_lab_star hlaw _)) Assn.star_assoc_wk))
      Assn.star_assoc_mp
  | forkTotal _ hP hH hc _ _ ih =>
    intro μ' l₀ L t F hμ ht
    exact .conseq μ' (Std.CDerRev.forkObs μ' hP hH (hc.toCDer.toMode_reg hμ) (.conseq μ'
      (ih μ' l₀ L.wk t.wk F.wk hμ (ht.wk_lab_star hlaw _)) Assn.star_assoc_wk))
      Assn.star_assoc_mp
  | join _ _ ih =>
    intro μ' l₀ L t F hμ ht
    obtain rfl := hμ.eq_part
    exact .conseq .part (.join (.conseq .part (ih .part l₀ L t F hμ ht) Assn.star_assoc_mpr))
      Assn.star_assoc_mp
  | joinTotal _ hb _ ih =>
    intro μ' l₀ L t F hμ ht
    exact .conseq μ' (Std.CDerRev.joinObs μ' hb (.conseq μ' (ih μ' l₀ L t F hμ ht)
      Assn.star_assoc_mpr)) Assn.star_assoc_mp
  | detach _ μ he _ ih =>
    intro μ' l₀ L t F hμ ht
    exact .conseq μ' (.detach μ' he (ih μ' l₀ L t F hμ ht)) Assn.star_assoc_mp
  | newlock _ μ hR' hH _ ih =>
    intro μ' l₀ L t F hμ ht
    exact .conseq μ' (.newlock μ' hR' (fun h => hH (hμ h)) (.conseq μ'
      (ih μ' l₀ L.wk t.wk F.wk hμ (ht.wk_lab_star hlaw _)) Assn.star_assoc_wk))
      Assn.star_assoc_mp
  | acquire _ μ hb _ ih =>
    intro μ' l₀ L t F hμ ht
    exact .conseq μ' (.acquire μ' (fun h => hb (hμ h)) (.conseq μ' (ih μ' l₀ L t F hμ ht)
      Assn.star_assoc_mpr)) Assn.star_assoc_mp
  | acquire1 _ μ hb _ ih =>
    intro μ' l₀ L t F hμ ht
    exact .conseq μ' (.acquire1 μ' (fun h => hb (hμ h)) (.conseq μ' (ih μ' l₀ L t F hμ ht)
      Assn.star_assoc_mpr)) Assn.star_assoc_mp
  | release _ μ hH _ ih =>
    intro μ' l₀ L t F hμ ht
    exact .conseq μ' (.release μ' (fun h => hH (hμ h)) (.conseq μ' (ih μ' l₀ L t F hμ ht)
      Assn.star_assoc_mpr)) Assn.star_assoc_mp
  | destroy _ μ _ ih =>
    intro μ' l₀ L t F hμ ht
    exact .conseq μ' (.destroy μ' (.conseq μ' (ih μ' l₀ L t F hμ ht) Assn.star_assoc_mpr))
      Assn.star_assoc_mp
  | subEffectReg _ μ _ hle ih =>
    intro μ' l₀ L t F hμ ht
    exact .subEffectReg μ' (ih μ' l₀ L t F hμ ht) (𝓔.le_frame F hle)
  | thenReg hc => exact absurd rfl (hR _ hc).1
  | thenLab hc => exact absurd rfl (hR _ hc).2.1
  | roInv hc => exact absurd rfl (hR _ hc).2.2
  | eqEffectReg _ μ h₁ h₂ h₃ ih _ ih' =>
    intro μ' l₀ L t F hμ ht
    have htp := ht.toMode_lab (Mode.Below.part _)
    have e₁ := ih .part l₀ L t F (Mode.Below.part _) htp
    have e₂ := ih' .part l₀ L t F (Mode.Below.part _) htp
    have s₁ := CDerRev.sletReg .part htp
      (.frameReg .part (h₁.toCDer.toMode_reg (Mode.Below.part _)) F)
    have s₂ := CDerRev.sletReg .part htp (.frameReg .part h₃.toCDer F)
    exact .eqEffectReg μ' (ih μ' l₀ L t F hμ ht)
      (.transReg (.symmReg (.stoupBetaReg s₁ e₁))
        (.transReg (.congSletReg (.reflLab htp) (.eqFrameReg h₂.toCDer F)) (.stoupBetaReg s₂ e₂)))
      e₂
  | eqEffectLab _ μ h₁ hM h₂ h₃ ih _ ih' =>
    intro μ' l₀ L t F hμ ht
    have htp := ht.toMode_lab (Mode.Below.part _)
    have e₁ := ih .part l₀ L t F (Mode.Below.part _) htp
    have e₂ := ih' .part l₀ L t F (Mode.Below.part _) htp
    have s₁ := CDerRev.sletLab .part htp
      (.frameLab .part (h₁.toCDer.toMode_lab (Mode.Below.part _)) F)
    have s₂ := CDerRev.sletLab .part htp (.frameLab .part h₃.toCDer F)
    have hM' := LTyR.star_set_eq hM F
    exact .eqEffectLab μ' (ih μ' l₀ L t F hμ ht) hM'
      (.transLab (.effLab (.symmLab (.stoupBetaLab s₁ e₁)) rfl hM')
        (.transLab (.congSletLab (.reflLab htp) (.eqFrameLab h₂.toCDer F)) (.stoupBetaLab s₂ e₂)))
      e₂
  | _ => trivial

section Statements

variable {R : CRuleRev → Prop} (hlaw : CLawRev.SubstClosed 𝓔 Ax)
  (hR : ∀ c, R c → c ≠ .thenReg ∧ c ≠ .thenLab ∧ c ≠ .roInv) {μ μ' : Mode} {l₀ l k : S.LTy}
  {L : LTyR T.parts Γ l₀} {M : LTyR T.parts Γ l} {t : CTm T Γ l₀ (.lab l)}

include hlaw hR

theorem CDerOnRev.proof_ssubst_frame_reg {r : CTm T Γ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (hr : CDerOnRev Sg 𝓔 Ax R (.reg μ M r P ε)) (hμ : Mode.Below μ' μ) (F : CAssn T Γ)
    (ht : CDerRev Sg 𝓔 Ax (.lab μ' L t (M.star F))) :
    CDerRev Sg 𝓔 Ax (.reg μ' L (r.ssubst t) (P.star F) ε) :=
  hr.proof_stoupOK hlaw hR μ' l₀ L t F hμ ht

theorem CDerOnRev.proof_ssubst_frame_lab {s : CTm T Γ l (.lab k)} {K : LTyR T.parts Γ k}
    (hs : CDerOnRev Sg 𝓔 Ax R (.lab μ M s K)) (hμ : Mode.Below μ' μ) (F : CAssn T Γ)
    (ht : CDerRev Sg 𝓔 Ax (.lab μ' L t (M.star F))) :
    CDerRev Sg 𝓔 Ax (.lab μ' L (s.ssubst t) (K.star F)) :=
  hs.proof_stoupOK hlaw hR μ' l₀ L t F hμ ht

theorem CDerOnRev.proof_ssubst_reg {r : CTm T Γ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (hr : CDerOnRev Sg 𝓔 Ax R (.reg μ M r P ε)) (hμ : Mode.Below μ' μ)
    (ht : CDerRev Sg 𝓔 Ax (.lab μ' L t M)) : CDerRev Sg 𝓔 Ax (.reg μ' L (r.ssubst t) P ε) :=
  .conseq μ' (hr.proof_ssubst_frame_reg hlaw hR hμ Assn.emp (.subLab μ' ht (SubDRev.star_emp M)))
    (Std.entails_of_eq (Std.star_emp P).symm)

theorem CDerOnRev.proof_ssubst_lab {s : CTm T Γ l (.lab k)} {K : LTyR T.parts Γ k}
    (hs : CDerOnRev Sg 𝓔 Ax R (.lab μ M s K)) (hμ : Mode.Below μ' μ)
    (ht : CDerRev Sg 𝓔 Ax (.lab μ' L t M)) : CDerRev Sg 𝓔 Ax (.lab μ' L (s.ssubst t) K) :=
  .subLab μ' (hs.proof_ssubst_frame_lab hlaw hR hμ Assn.emp (.subLab μ' ht (SubDRev.star_emp M)))
    (SubDRev.emp_star K)

theorem CDerOnRev.proof_ssubst_eqReg {b : Bool} {t' : CTm T Γ l₀ (.lab l)} {r r' : CTm T Γ l .reg}
    {P : CAssn T Γ} {ε ε' : 𝓔.E Γ} (ht : CDerRev Sg 𝓔 Ax (.lab .part L t M))
    (ht' : CDerRev Sg 𝓔 Ax (.lab .part L t' M)) (hr : CDerOnRev Sg 𝓔 Ax R (.reg .part M r P ε))
    (hr' : CDerOnRev Sg 𝓔 Ax R (.reg .part M r' P ε')) (et : CDerRev Sg 𝓔 Ax (.eqLab b L t t' M))
    (er : CDerRev Sg 𝓔 Ax (.eqReg b M r r' P)) :
    CDerRev Sg 𝓔 Ax (.eqReg b L (r.ssubst t) (r'.ssubst t') P) :=
  .transReg (.symmReg (.stoupBetaReg (.sletReg .part ht hr.toCDer)
      (hr.proof_ssubst_reg hlaw hR (Mode.Below.refl _) ht)))
    (.transReg (.congSletReg et er) (.stoupBetaReg (.sletReg .part ht' hr'.toCDer)
      (hr'.proof_ssubst_reg hlaw hR (Mode.Below.refl _) ht')))

theorem CDerOnRev.proof_ssubst_eqLab {b : Bool} {t' : CTm T Γ l₀ (.lab l)} {s s' : CTm T Γ l (.lab k)}
    {K : LTyR T.parts Γ k} (ht : CDerRev Sg 𝓔 Ax (.lab .part L t M))
    (ht' : CDerRev Sg 𝓔 Ax (.lab .part L t' M)) (hs : CDerOnRev Sg 𝓔 Ax R (.lab .part M s K))
    (hs' : CDerOnRev Sg 𝓔 Ax R (.lab .part M s' K)) (et : CDerRev Sg 𝓔 Ax (.eqLab b L t t' M))
    (es : CDerRev Sg 𝓔 Ax (.eqLab b M s s' K)) :
    CDerRev Sg 𝓔 Ax (.eqLab b L (s.ssubst t) (s'.ssubst t') K) :=
  .transLab (.symmLab (.stoupBetaLab (.sletLab .part ht hs.toCDer)
      (hs.proof_ssubst_lab hlaw hR (Mode.Below.refl _) ht)))
    (.transLab (.congSletLab et es) (.stoupBetaLab (.sletLab .part ht' hs'.toCDer)
      (hs'.proof_ssubst_lab hlaw hR (Mode.Below.refl _) ht')))

end Statements

end Ref

end SSA
