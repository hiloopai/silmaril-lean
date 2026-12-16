module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.MetaLaw.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaLaw.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {𝓔 : CEffAlgD16 T} {Sg : SpecsD16 I} {Ax : CAxD16 T} {Γ : Ctx S}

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

theorem CLawD16.proof_frameClosed (hAx : CAxD16.FrameClosed Ax) : CLawD16.FrameClosed 𝓔 Ax := by
  intro Ty b Γ l L r r' P F h
  cases h with
  | ax h => exact .ax (hAx F h)
  | observe => exact .observe _ _ (by side_frame) (AssnD16.star_entails_star_top ‹_›)
  | forkFirst =>
    rule_by_tag SSA.Ref.CLawD16 <;> first
      | assumption
      | exact AssnD16.IsPure.of_star ‹AssnD16.IsPure _› ‹_›
      | exact .of ‹_›
  | forkPast =>
    rw [Std.star_assocD16]
    rule_by_tag SSA.Ref.CLawD16 <;> first | assumption | exact .reg F ‹_›
  | acquireRelease =>
    rw [Std.star_assocD16]
    rule_by_tag SSA.Ref.CLawD16
  | discard | duplicate =>
    rule_by_tag SSA.Ref.CLawD16 <;> first | assumption | exact .reg F ‹_›
  | commuteRo =>
    rename_i hro₁ hro₂ r h₁ h₂
    exact .commuteRo r (.reg F h₁) hro₁ (.reg F h₂) hro₂
  | _ => rule_by_tag SSA.Ref.CLawD16

theorem CTmD16.proof_subst_ren_swap {Γ Δ : Ctx S} {l : S.LTy} {P : S.CTy} {A B : S.Ty}
    (r : CTmD16 T (B :: A :: Γ) l P) (σ : Subst Γ Δ) :
    (r.ren Ren.swap).subst σ.lift.lift = (r.subst σ.lift.lift).ren Ren.swap := by
  rw [← CTmD16.subst_ofRen, ← CTmD16.subst_ofRen, CTmD16.subst_subst, CTmD16.subst_subst,
    Subst.swap_comp_lift]

theorem CTmD16.proof_subst_ren_wk_lift {Γ Δ : Ctx S} {l : S.LTy} {P : S.CTy} {A B : S.Ty}
    (r : CTmD16 T (B :: Γ) l P) (σ : Subst Γ Δ) :
    (r.ren (Ren.wk (A := A)).lift).subst σ.lift.lift = (r.subst σ.lift).ren Ren.wk.lift := by
  rw [← CTmD16.subst_ofRen, ← CTmD16.subst_ofRen, CTmD16.subst_subst, CTmD16.subst_subst,
    Subst.wk_lift_comp_lift]

theorem AssnD16.proof_substS_ren_wk_lift {Γ Δ : Ctx S} {A B : S.Ty} (Q : AssnD16 I (B :: Γ))
    (σ : Subst Γ Δ) :
    (Q.ren (Ren.wk (A := A)).lift).substS σ.lift.lift = (Q.substS σ.lift).ren Ren.wk.lift := by
  rw [← AssnD16.substS_ofRen, ← AssnD16.substS_ofRen, AssnD16.substS_substS, AssnD16.substS_substS,
    Subst.wk_lift_comp_lift]

theorem CTmD16.Local.proof_subst {Γ Δ : Ctx S} {l : S.LTy} {P : S.CTy} {r : CTmD16 T Γ l P}
    (h : r.Local) (σ : Subst Γ Δ) : (r.subst σ).Local := by
  induction r generalizing Δ <;> simp_all [CTmD16.Local, CTmD16.subst]

theorem CJudgD16.SubstImage.proof_reg {Ty : CJudgD16 T 𝓔 → Prop} {Γ Δ : Ctx S} {μ : Mode} {l : S.LTy}
    {L : LTyRD16 T.parts Γ l} {r : CTmD16 T Γ l .reg} {P : CAssnD16 T Γ} {ε : 𝓔.E Γ} (σ : Subst Γ Δ)
    (h : Ty (.reg μ L r P ε)) :
    CJudgD16.SubstImage Ty (.reg μ (L.substS σ) (r.subst σ) (P.substS σ) (𝓔.subst σ ε)) :=
  CJudgD16.SubstImage.mk (j := .reg μ L r P ε) σ h

/-- The substitution goes into the two sides of a law. -/
local macro "law_subst" : tactic =>
  `(tactic| simp only [CTmD16.subst, CTmD16.subst_wk, CTmD16.subst_subst₁, CTmD16.proof_subst_ren_swap,
      CTmD16.proof_subst_ren_wk_lift, AssnD16.proof_substS_ren_wk_lift, Tm.subst_wk,
      Tm.subst_lift_z, Tm.subst_lift_lift_sz, csubst])

theorem CLawD16.proof_substClosed (hAx : CAxD16.SubstClosed Ax) : CLawD16.SubstClosed 𝓔 Ax := by
  intro Ty b Γ Δ l L r r' P σ h
  cases h with
  | ax h => exact .ax (hAx σ h)
  | commuteRo =>
    rename_i hro₁ hro₂ r h₁ h₂
    have h₁' := CJudgD16.SubstImage.proof_reg σ h₁
    have h₂' := CJudgD16.SubstImage.proof_reg σ h₂
    simp only [csubst] at h₁' h₂'
    law_subst
    exact .commuteRo _ h₁' ((𝓔.pred_subst _ _ _).2 hro₁) h₂' ((𝓔.pred_subst _ _ _).2 hro₂)
  | _ =>
    law_subst
    rule_by_tag SSA.Ref.CLawD16 <;> first
      | exact AssnD16.IsPure.substS ‹AssnD16.IsPure _› σ
      | exact AssnD16.Entails.substS ‹_› _
      | exact CTmD16.Local.proof_subst ‹_› _
      | exact (𝓔.pred_subst _ _ _).2 ‹_›
      | (intro δ hne
         rw [RTmD16.fam_substS]
         apply_assumption
         exact CAssnD16.nonempty_of_substS σ rfl hne)
      | (have h := AssnD16.Entails.substS ‹AssnD16.Entails _ _› σ
         simp only [csubst] at h
         exact h)
      | (have h := CJudgD16.SubstImage.proof_reg σ ‹Ty _›
         first | exact h | (simp only [csubst] at h; exact h))

end Ref

end SSA
