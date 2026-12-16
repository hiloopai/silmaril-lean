module

public import Silmaril.SSA.KrishnaswamiValidity.Conc.MetaLaw.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/MetaLaw.lean
   Revision 6e048a653d77c3682827cb4f9676d39c2986063a. See docs/ssa/ssa-v2/krishnaswami-validity.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {𝓔 : Graded.CEffAlg T} {Sg : SpecsD16 I} {Ax : CAx9BA T} {Γ : Ctx S}
      {ξ : Comp Γ}

/-- A side condition of a law, asked where the precondition holds, beside a frame: the framed
precondition has a state only where the precondition has one. -/
local macro "side_frame" : tactic =>
  `(tactic| first
    | assumption
    | (intro γ hne
       apply_assumption
       first
         | exact AssnD16.nonempty_of_star hne
         | exact AssnD16.nonempty_of_star_frame hne))

theorem Graded.CLaw.proof_frameClosed (hAx : CAx9BA.FrameClosed Ax) : Graded.CLaw.FrameClosed 𝓔 Ax := by
  intro Ty b Γ ξ l L r r' P F h
  cases h with
  | ax h => exact .ax (hAx F h)
  | observe => exact .observe _ _ (by side_frame) (AssnD16.star_entails_star_top ‹_›)
  | forkFirst =>
    rule_by_tag SSA.Ref.Graded.CLaw <;> first
      | assumption
      | exact AssnD16.IsPure.of_star ‹AssnD16.IsPure _› ‹_›
      | exact .of ‹_›
  | forkPast =>
    rw [Std.star_assocD16]
    rule_by_tag SSA.Ref.Graded.CLaw <;> first | assumption | exact .reg F ‹_›
  | acquireRelease =>
    rw [Std.star_assocD16]
    rule_by_tag SSA.Ref.Graded.CLaw
  | discard | duplicate =>
    rule_by_tag SSA.Ref.Graded.CLaw <;> first | assumption | exact .reg F ‹_›
  | commuteRo r h₁ hro₁ h₂ hro₂ =>
    exact .commuteRo r (.reg F h₁) hro₁ (.reg F h₂) hro₂
  | _ => rule_by_tag SSA.Ref.Graded.CLaw

theorem Graded.CJudg.SubstImage.proof_reg {Ty : Graded.CJudg T 𝓔 → Prop} {Γ Δ : Ctx S} {ζ : Comp Δ} {ξ : Comp Γ}
    {μ : Mode} {l : S.LTy}
    {L : LTyRD16 T.parts Γ l} {r : CTm9BA T Γ ξ l .reg} {P : CAssnD16 T Γ} {ε : 𝓔.E Γ} (σ : MSubst ξ ζ)
    (h : Ty (.reg μ L r P ε)) :
    Graded.CJudg.SubstImage Ty (.reg μ (L.substS σ.all) (r.subst σ) (P.substS σ.all) (𝓔.subst σ.all ε)) :=
  Graded.CJudg.SubstImage.mk (j := .reg μ L r P ε) σ h

/-- The substitution goes into the two sides of a law. -/
local macro "law_subst" : tactic =>
  `(tactic| simp only [CTm9BA.subst, CTm9BA.subst_wk, CTm9BA.subst_wkG, CTm9BA.subst_gsubst₁,
      CTm9BA.subst_subst₁, CTm9BA.subst_ren_swap,
      CTm9BA.subst_ren_wk_lift, AssnD16.substS_ren_wk_lift, Tm.subst_wk,
      MSubst.liftC_val, MSubst.liftC_all, Tm.subst_lift_z, SSA.Ref.Tm.subst_lift_lift_sz, csubst])

theorem Graded.CLaw.proof_substClosed (hAx : CAx9BA.SubstClosed Ax) : Graded.CLaw.SubstClosed 𝓔 Ax := by
  intro Ty b Γ Δ ξ ζ l L r r' P σ h
  cases h with
  | ax h => exact .ax (hAx σ h)
  | commuteRo r h₁ hro₁ h₂ hro₂ =>
    have h₁' := Graded.CJudg.SubstImage.proof_reg σ h₁
    have h₂' := Graded.CJudg.SubstImage.proof_reg σ h₂
    simp only [csubst] at h₁' h₂'
    law_subst
    exact .commuteRo _ h₁' ((𝓔.pred_subst _ _ _).2 hro₁) h₂' ((𝓔.pred_subst _ _ _).2 hro₂)
  | _ =>
    law_subst
    rule_by_tag SSA.Ref.Graded.CLaw <;> first
      | exact AssnD16.IsPure.substS ‹AssnD16.IsPure _› σ.all
      | exact AssnD16.Entails.substS ‹_› _
      | exact CTm9BA.Local.subst ‹_› _
      | exact (𝓔.pred_subst _ _ _).2 ‹_›
      | (intro δ hne
         rw [RTmD16.fam_substS]
         apply_assumption
         exact CAssnD16.nonempty_of_substS σ.all rfl hne)
      | (have h := AssnD16.Entails.substS ‹AssnD16.Entails _ _› σ.all
         simp only [csubst] at h
         exact h)
      | (have h := Graded.CJudg.SubstImage.proof_reg σ ‹Ty _›
         first | exact h | (simp only [csubst] at h; exact h))

end Ref

end SSA
