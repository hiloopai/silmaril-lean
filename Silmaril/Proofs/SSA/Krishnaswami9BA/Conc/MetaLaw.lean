module

public import Silmaril.SSA.Krishnaswami9BA.Conc.MetaLaw.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaLaw.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {𝓔 : CEffAlg9BA T} {Sg : SpecsD16 I} {Ax : CAx9BA T} {Γ : Ctx S}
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

theorem CLaw9BA.proof_frameClosed (hAx : CAx9BA.FrameClosed Ax) : CLaw9BA.FrameClosed 𝓔 Ax := by
  intro Ty b Γ ξ l L r r' P F h
  cases h with
  | ax h => exact .ax (hAx F h)
  | observe => exact .observe _ _ (by side_frame) (AssnD16.star_entails_star_top ‹_›)
  | forkFirst =>
    rule_by_tag SSA.Ref.CLaw9BA <;> first
      | assumption
      | exact AssnD16.IsPure.of_star ‹AssnD16.IsPure _› ‹_›
      | exact .of ‹_›
  | forkPast =>
    rw [Std.star_assocD16]
    rule_by_tag SSA.Ref.CLaw9BA <;> first | assumption | exact .reg F ‹_›
  | acquireRelease =>
    rw [Std.star_assocD16]
    rule_by_tag SSA.Ref.CLaw9BA
  | discard | duplicate =>
    rule_by_tag SSA.Ref.CLaw9BA <;> first | assumption | exact .reg F ‹_›
  | commuteRo r h₁ hro₁ h₂ hro₂ =>
    exact .commuteRo r (.reg F h₁) hro₁ (.reg F h₂) hro₂
  | _ => rule_by_tag SSA.Ref.CLaw9BA

theorem MSubst.proof_swap_comp_lift {Γ Δ : Ctx S} {ξ : Comp Γ} {ζ : Comp Δ} {A B : S.Ty}
    (σ : MSubst ξ ζ) :
    (MSubst.ofRen (MRen.swap9BA (A := A) (B := B))).comp σ.liftC.liftC =
      σ.liftC.liftC.comp (MSubst.ofRen MRen.swap9BA) :=
  MSubst.ext' (Subst.swap_comp_lift σ.all) (Subst.swap_comp_lift σ.val)

theorem MSubst.proof_wk_lift_comp_lift {Γ Δ : Ctx S} {ξ : Comp Γ} {ζ : Comp Δ} {A B : S.Ty}
    (σ : MSubst ξ ζ) :
    (MSubst.ofRen (MRen.wkC (A := A)).liftC).comp σ.liftC.liftC =
      (σ.liftC (A := B)).comp (MSubst.ofRen MRen.wkC.liftC) :=
  MSubst.ext' (Subst.wk_lift_comp_lift σ.all) (Subst.wk_lift_comp_lift σ.val)

theorem CTm9BA.proof_subst_ren_swap {Γ Δ : Ctx S} {ξ : Comp Γ} {ζ : Comp Δ} {l : S.LTy} {P : S.CTy}
    {A B : S.Ty} (r : CTm9BA T (B :: A :: Γ) ξ.c.c l P) (σ : MSubst ξ ζ) :
    (r.ren MRen.swap9BA).subst σ.liftC.liftC = (r.subst σ.liftC.liftC).ren MRen.swap9BA := by
  rw [← CTm9BA.subst_ofRen, ← CTm9BA.subst_ofRen, CTm9BA.subst_subst, CTm9BA.subst_subst,
    MSubst.proof_swap_comp_lift]

theorem CTm9BA.proof_subst_ren_wk_lift {Γ Δ : Ctx S} {ξ : Comp Γ} {ζ : Comp Δ} {l : S.LTy} {P : S.CTy}
    {A B : S.Ty} (r : CTm9BA T (B :: Γ) ξ.c l P) (σ : MSubst ξ ζ) :
    (r.ren (MRen.wkC (A := A)).liftC).subst σ.liftC.liftC =
      (r.subst σ.liftC).ren MRen.wkC.liftC := by
  rw [← CTm9BA.subst_ofRen, ← CTm9BA.subst_ofRen, CTm9BA.subst_subst, CTm9BA.subst_subst,
    MSubst.proof_wk_lift_comp_lift]

theorem CTm9BA.Local.proof_subst {Γ Δ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {P : S.CTy} {r : CTm9BA T Γ ξ l P}
    (h : r.Local) {ζ : Comp Δ} (σ : MSubst ξ ζ) : (r.subst σ).Local := by
  induction r generalizing Δ <;> simp_all [CTm9BA.Local, CTm9BA.subst]

theorem CJudg9BA.SubstImage.proof_reg {Ty : CJudg9BA T 𝓔 → Prop} {Γ Δ : Ctx S} {ζ : Comp Δ} {ξ : Comp Γ}
    {μ : Mode} {l : S.LTy}
    {L : LTyRD16 T.parts Γ l} {r : CTm9BA T Γ ξ l .reg} {P : CAssnD16 T Γ} {ε : 𝓔.E Γ} (σ : MSubst ξ ζ)
    (h : Ty (.reg μ L r P ε)) :
    CJudg9BA.SubstImage Ty (.reg μ (L.substS σ.all) (r.subst σ) (P.substS σ.all) (𝓔.subst σ.all ε)) :=
  CJudg9BA.SubstImage.mk (j := .reg μ L r P ε) σ h

/-- The substitution goes into the two sides of a law. -/
local macro "law_subst" : tactic =>
  `(tactic| simp only [CTm9BA.subst, CTm9BA.subst_wk, CTm9BA.subst_wkG, CTm9BA.subst_gsubst₁,
      CTm9BA.subst_subst₁, CTm9BA.proof_subst_ren_swap,
      CTm9BA.proof_subst_ren_wk_lift, AssnD16.substS_ren_wk_lift, Tm.subst_wk,
      MSubst.liftC_val, MSubst.liftC_all, Tm.subst_lift_z, SSA.Ref.Tm.subst_lift_lift_sz, csubst])

theorem CLaw9BA.proof_substClosed (hAx : CAx9BA.SubstClosed Ax) : CLaw9BA.SubstClosed 𝓔 Ax := by
  intro Ty b Γ Δ ξ ζ l L r r' P σ h
  cases h with
  | ax h => exact .ax (hAx σ h)
  | commuteRo r h₁ hro₁ h₂ hro₂ =>
    have h₁' := CJudg9BA.SubstImage.proof_reg σ h₁
    have h₂' := CJudg9BA.SubstImage.proof_reg σ h₂
    simp only [csubst] at h₁' h₂'
    law_subst
    exact .commuteRo _ h₁' ((𝓔.pred_subst _ _ _).2 hro₁) h₂' ((𝓔.pred_subst _ _ _).2 hro₂)
  | _ =>
    law_subst
    rule_by_tag SSA.Ref.CLaw9BA <;> first
      | exact AssnD16.IsPure.substS ‹AssnD16.IsPure _› σ.all
      | exact AssnD16.Entails.substS ‹_› _
      | exact CTm9BA.Local.proof_subst ‹_› _
      | exact (𝓔.pred_subst _ _ _).2 ‹_›
      | (intro δ hne
         rw [RTmD16.fam_substS]
         apply_assumption
         exact CAssnD16.nonempty_of_substS σ.all rfl hne)
      | (have h := AssnD16.Entails.substS ‹AssnD16.Entails _ _› σ.all
         simp only [csubst] at h
         exact h)
      | (have h := CJudg9BA.SubstImage.proof_reg σ ‹Ty _›
         first | exact h | (simp only [csubst] at h; exact h))

end Ref

end SSA
