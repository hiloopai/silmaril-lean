module

public import Silmaril.SSA.Krishnaswami.Conc.MetaLaw.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.MetaFrame.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaLaw.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {𝓔 : CEffAlgRev T} {Sg : Specs I} {Ax : CAx T} {Γ : Ctx S}

theorem CJudgRev.FrameImage.proof_of {Ty : CJudgRev T 𝓔 → Prop} {j : CJudgRev T 𝓔} (h : Ty j) :
    CJudgRev.FrameImage Ty j := by
  have h' := CJudgRev.FrameImage.mk (Assn.emp : CAssn T j.ctx) h
  rwa [CJudgRev.star_emp] at h'

theorem CJudgRev.FrameImage.proof_reg {Ty : CJudgRev T 𝓔 → Prop} {μ : Mode} {l : S.LTy}
    {L : LTyR T.parts Γ l} {r : CTm T Γ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ} (F : CAssn T Γ)
    (h : Ty (.reg μ L r P ε)) : CJudgRev.FrameImage Ty (.reg μ (L.star F) r (P.star F) ε) :=
  CJudgRev.FrameImage.mk (j := .reg μ L r P ε) F h

theorem CLawRev.proof_frameClosed (hAx : CAx.FrameClosed Ax) : CLawRev.FrameClosed 𝓔 Ax := by
  intro Ty b Γ l L r r' P F h
  cases h with
  | ax h => exact .ax (hAx F h)
  | observe => exact .observe _ _ ‹_› (Assn.star_entails_star_top ‹_›)
  | exhaleWeaken =>
    rw [Std.star_assoc]
    rule_by_tag SSA.Ref.CLawRev <;> assumption
  | forkFirst => rule_by_tag SSA.Ref.CLawRev <;> first | assumption | exact .proof_of ‹_›
  | forkPast =>
    rw [Std.star_assoc]
    rule_by_tag SSA.Ref.CLawRev <;> first | assumption | exact .proof_reg F ‹_›
  | acquireRelease =>
    rw [Std.star_assoc]
    rule_by_tag SSA.Ref.CLawRev
  | discard | duplicate =>
    rule_by_tag SSA.Ref.CLawRev <;> first | assumption | exact .proof_reg F ‹_›
  | commuteRo =>
    rename_i hro₁ hro₂ r h₁ h₂
    exact .commuteRo r (.proof_reg F h₁) hro₁ (.proof_reg F h₂) hro₂
  | _ => rule_by_tag SSA.Ref.CLawRev <;> assumption

theorem CJudgRev.SubstImage.proof_reg {Ty : CJudgRev T 𝓔 → Prop} {Γ Δ : Ctx S} {μ : Mode} {l : S.LTy}
    {L : LTyR T.parts Γ l} {r : CTm T Γ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ} (σ : Subst Γ Δ)
    (h : Ty (.reg μ L r P ε)) :
    CJudgRev.SubstImage Ty (.reg μ (L.substS σ) (r.subst σ) (P.substS σ) (𝓔.subst σ ε)) :=
  CJudgRev.SubstImage.mk (j := .reg μ L r P ε) σ h

/-- The substitution goes into the two sides of a law. -/
local macro "law_subst" : tactic =>
  `(tactic| simp only [CTm.subst, CTm.subst_wk, CTm.subst_subst₁, CTm.subst_ren_swap,
      CTm.subst_ren_wk_lift, Assn.substS_ren_wk_lift, CTm.subst_havoc, Tm.subst_wk,
      Tm.subst_lift_z, Tm.subst_lift_lift_sz, csubst])

theorem CLawRev.proof_substClosed (hAx : CAx.SubstClosed Ax) : CLawRev.SubstClosed 𝓔 Ax := by
  intro Ty b Γ Δ l L r r' P σ h
  cases h with
  | ax h => exact .ax (hAx σ h)
  | commuteRo =>
    rename_i hro₁ hro₂ r h₁ h₂
    have h₁' := CJudgRev.SubstImage.proof_reg σ h₁
    have h₂' := CJudgRev.SubstImage.proof_reg σ h₂
    simp only [csubst] at h₁' h₂'
    law_subst
    exact .commuteRo _ h₁' ((𝓔.pred_subst _ _ _).2 hro₁) h₂' ((𝓔.pred_subst _ _ _).2 hro₂)
  | _ =>
    law_subst
    rule_by_tag SSA.Ref.CLawRev <;> first
      | assumption
      | exact Assn.Entails.substS ‹_› _
      | exact Assn.Avail.substS ‹_› _
      | exact Assn.AvailNu.substS ‹_› _
      | exact CTm.Local.subst ‹_› _
      | exact (𝓔.pred_subst _ _ _).2 ‹_›
      | (intro δ; rw [RTm.fam_substS]; apply_assumption)
      | (intro δ; rw [← Assn.substS_wk, RTm.fam_substS]; apply_assumption)
      | (have h := Assn.Entails.substS ‹Assn.Entails _ _› σ
         simp only [csubst] at h
         exact h)
      | (have h := CJudgRev.SubstImage.proof_reg σ ‹Ty _›
         first | exact h | (simp only [csubst] at h; exact h))

end Ref

end SSA
