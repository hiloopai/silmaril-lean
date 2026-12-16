module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.MetaLaw.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/MetaLaw.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

public section

namespace SSA.Designated

open _root_.SSA.Ref

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {T : ThrModel I 𝒩} {𝓔 : CEffAlg T} {Sg : Specs I} {Ax : CAx T}
  {Γ : Ctx S}
      {ξ : Comp Γ}

/-- A side condition of a law, asked where the precondition holds, beside a frame: the framed
precondition has a state only where the precondition has one. -/
local macro "side_frame" : tactic =>
  `(tactic| first
    | assumption
    | (intro γ hne
       apply_assumption
       first
         | exact Assn.nonempty_of_star hne
         | exact Assn.nonempty_of_star_frame hne))

theorem CLaw.proof_frameClosed (hAx : CAx.FrameClosed Ax) : CLaw.FrameClosed 𝓔 Ax := by
  intro Ty b Γ ξ l L r r' P F h
  cases h with
  | ax h => exact .ax (hAx F h)
  | observe => exact .observe _ _ (by side_frame) (Assn.star_entails_star_top ‹_›)
  | forkFirst =>
    rule_by_tag SSA.Designated.Ref.CLaw <;> first
      | assumption
      | exact Assn.IsPure.of_star ‹Assn.IsPure _› ‹_›
      | exact .of ‹_›
  | forkPast =>
    rw [Ref.star_assoc]
    rule_by_tag SSA.Designated.Ref.CLaw <;> first | assumption | exact .reg F ‹_›
  | acquireRelease =>
    rw [Ref.star_assoc]
    rule_by_tag SSA.Designated.Ref.CLaw
  | discard | duplicate =>
    rule_by_tag SSA.Designated.Ref.CLaw <;> first | assumption | exact .reg F ‹_›
  | commuteRo r h₁ hro₁ h₂ hro₂ =>
    exact .commuteRo r (.reg F h₁) hro₁ (.reg F h₂) hro₂
  | _ => rule_by_tag SSA.Designated.Ref.CLaw

theorem CTm.Local.proof_subst {Γ Δ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {P : S.CTy} {r : CTm T Γ ξ l P}
    (h : r.Local) {ζ : Comp Δ} (σ : MSubst ξ ζ) : (r.subst σ).Local := by
  induction r generalizing Δ <;> simp_all [CTm.Local, CTm.subst]

theorem CJudg.SubstImage.proof_reg {Ty : CJudg T 𝓔 → Prop} {Γ Δ : Ctx S} {ζ : Comp Δ} {ξ : Comp Γ}
    {μ : Mode} {l : S.LTy}
    {L : LTyR T.parts Γ l} {r : CTm T Γ ξ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ} (σ : MSubst ξ ζ)
    (h : Ty (.reg μ L r P ε)) :
    CJudg.SubstImage Ty (.reg μ (L.substS σ.all) (r.subst σ) (P.substS σ.all) (𝓔.subst σ.all ε)) :=
  CJudg.SubstImage.mk (j := .reg μ L r P ε) σ h

/-- The substitution goes into the two sides of a law. -/
local macro "law_subst" : tactic =>
  `(tactic| simp only [CTm.subst, CTm.subst_wk, CTm.subst_wkG, CTm.subst_gsubst₁,
      CTm.subst_subst₁, CTm.subst_ren_swap,
      CTm.subst_ren_wk_lift, Assn.substS_ren_wk_lift, Tm.subst_wk,
      MSubst.liftC_val, MSubst.liftC_all, Tm.subst_lift_z, Tm.subst_lift_lift_sz, csubst])

theorem CLaw.proof_substClosed (hAx : CAx.SubstClosed Ax) : CLaw.SubstClosed 𝓔 Ax := by
  intro Ty b Γ Δ ξ ζ l L r r' P σ h
  cases h with
  | ax h => exact .ax (hAx σ h)
  | commuteRo r h₁ hro₁ h₂ hro₂ =>
    have h₁' := CJudg.SubstImage.proof_reg σ h₁
    have h₂' := CJudg.SubstImage.proof_reg σ h₂
    simp only [csubst] at h₁' h₂'
    law_subst
    exact .commuteRo _ h₁' ((𝓔.pred_subst _ _ _).2 hro₁) h₂' ((𝓔.pred_subst _ _ _).2 hro₂)
  | _ =>
    law_subst
    rule_by_tag SSA.Designated.Ref.CLaw <;> first
      | exact Assn.IsPure.substS ‹Assn.IsPure _› σ.all
      | exact Assn.Entails.substS ‹_› _
      | exact CTm.Local.proof_subst ‹_› _
      | exact (𝓔.pred_subst _ _ _).2 ‹_›
      | (intro δ hne
         rw [RTm.fam_substS]
         apply_assumption
         exact CAssn.nonempty_of_substS σ.all rfl hne)
      | (have h := Assn.Entails.substS ‹Assn.Entails _ _› σ.all
         simp only [csubst] at h
         exact h)
      | (have h := CJudg.SubstImage.proof_reg σ ‹Ty _›
         first | exact h | (simp only [csubst] at h; exact h))

end Ref

end SSA.Designated
