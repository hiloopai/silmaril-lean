module

public import Silmaril.SSA.Krishnaswami.Conc.MetaLaw.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaLaw.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {𝓔 : CEffAlg T} {Sg : Specs I} {Ax : CAx T} {Γ : Ctx S}

theorem CLaw.proof_frameClosed (hAx : CAx.FrameClosed Ax) : CLaw.FrameClosed 𝓔 Ax := by
  intro Ty b Γ l L r r' P F h
  cases h with
  | ax h => exact .ax (hAx F h)
  | observe => exact .observe _ _ ‹_› (Assn.star_entails_star_top ‹_›)
  | exhaleWeaken =>
    rw [Std.star_assoc]
    rule_by_tag SSA.Ref.CLaw <;> assumption
  | forkFirst => rule_by_tag SSA.Ref.CLaw <;> first | assumption | exact .of ‹_›
  | forkPast =>
    rw [Std.star_assoc]
    rule_by_tag SSA.Ref.CLaw <;> first | assumption | exact .reg F ‹_›
  | acquireRelease =>
    rw [Std.star_assoc]
    rule_by_tag SSA.Ref.CLaw
  | discard | duplicate =>
    rule_by_tag SSA.Ref.CLaw <;> first | assumption | exact .reg F ‹_›
  | commuteRo =>
    rename_i hro₁ hro₂ r h₁ h₂
    exact .commuteRo r (.reg F h₁) hro₁ (.reg F h₂) hro₂
  | _ => rule_by_tag SSA.Ref.CLaw <;> assumption

theorem Tm.proof_wk_wk_subst_ofRen {Γ : Ctx S} {A B A' B' C : S.Ty} (a : Tm S .pure Γ C)
    (ρ : Ren (B :: A :: Γ) (B' :: A' :: Γ)) (hρ : ∀ D (y : Var Γ D), ρ (.s (.s y)) = .s (.s y)) :
    Tm.subst (Subst.ofRen ρ) a.wk.wk = a.wk.wk := by
  simp only [← Tm.subst_wk_eq, Tm.subst_subst]
  congr 1
  funext D y
  simp [Subst.comp, Subst.wk, Subst.ofRen, Tm.subst, hρ, Tm.up_pure]

theorem Subst.proof_swap_comp_lift {Γ Δ : Ctx S} {A B : S.Ty} (σ : Subst Γ Δ) :
    (Subst.ofRen (Ren.swap (A := A) (B := B))).comp σ.lift.lift =
      σ.lift.lift.comp (Subst.ofRen Ren.swap) := by
  funext C x
  match x with
  | .z => rfl
  | .s .z => rfl
  | .s (.s x) =>
    show ((σ x).wk.wk : Tm S .pure _ C).up = Tm.subst (Subst.ofRen Ren.swap) (σ x).wk.wk
    rw [Tm.up_pure]
    exact (Tm.proof_wk_wk_subst_ofRen (σ x) Ren.swap (fun _ _ => rfl)).symm

theorem Subst.proof_wk_lift_comp_lift {Γ Δ : Ctx S} {A B : S.Ty} (σ : Subst Γ Δ) :
    (Subst.ofRen (Ren.wk (A := A)).lift).comp σ.lift.lift =
      (σ.lift (A := B)).comp (Subst.ofRen Ren.wk.lift) := by
  funext C x
  match x with
  | .z => rfl
  | .s x =>
    show ((σ x).wk.wk : Tm S .pure _ C).up = Tm.subst (Subst.ofRen Ren.wk.lift) (σ x).wk
    rw [Tm.up_pure]
    simp only [← Tm.subst_wk_eq, Tm.subst_subst]
    congr 1

theorem CTm.proof_subst_ren_swap {Γ Δ : Ctx S} {l : S.LTy} {P : S.CTy} {A B : S.Ty}
    (r : CTm T (B :: A :: Γ) l P) (σ : Subst Γ Δ) :
    (r.ren Ren.swap).subst σ.lift.lift = (r.subst σ.lift.lift).ren Ren.swap := by
  rw [← CTm.subst_ofRen, ← CTm.subst_ofRen, CTm.subst_subst, CTm.subst_subst,
    Subst.proof_swap_comp_lift]

theorem CTm.proof_subst_ren_wk_lift {Γ Δ : Ctx S} {l : S.LTy} {P : S.CTy} {A B : S.Ty}
    (r : CTm T (B :: Γ) l P) (σ : Subst Γ Δ) :
    (r.ren (Ren.wk (A := A)).lift).subst σ.lift.lift = (r.subst σ.lift).ren Ren.wk.lift := by
  rw [← CTm.subst_ofRen, ← CTm.subst_ofRen, CTm.subst_subst, CTm.subst_subst,
    Subst.proof_wk_lift_comp_lift]

theorem Assn.proof_substS_ren_wk_lift {Γ Δ : Ctx S} {A B : S.Ty} (Q : Assn I (B :: Γ))
    (σ : Subst Γ Δ) :
    (Q.ren (Ren.wk (A := A)).lift).substS σ.lift.lift = (Q.substS σ.lift).ren Ren.wk.lift := by
  rw [← Assn.substS_ofRen, ← Assn.substS_ofRen, Assn.substS_substS, Assn.substS_substS,
    Subst.proof_wk_lift_comp_lift]

theorem CTm.proof_subst_havoc {Γ Δ : Ctx S} {l : S.LTy} (Q : Assn I Γ) (r : CTm T Γ l .reg)
    (σ : Subst Γ Δ) : (CTm.havoc Q r).subst σ = CTm.havoc (Q.substS σ) (r.subst σ) := by
  simp only [CTm.havoc, CTm.subst, csubst, CTm.subst_wk]

theorem CTm.Local.proof_subst {Γ Δ : Ctx S} {l : S.LTy} {P : S.CTy} {r : CTm T Γ l P}
    (h : r.Local) (σ : Subst Γ Δ) : (r.subst σ).Local := by
  induction r generalizing Δ <;> simp_all [CTm.Local, CTm.subst]

theorem Assn.AvailNu.proof_substS {Γ Δ : Ctx S} {A : S.Ty} {P : Assn I (A :: .base I.loc :: Γ)}
    (h : P.AvailNu) (σ : Subst Γ Δ) : (P.substS σ.lift.lift).AvailNu := fun δ w l hl hw => by
  obtain ⟨a, p, hp, hj⟩ := h (I.substEnv σ δ) w l (fun h => hl (supp_substEnv σ δ h)) hw
  refine ⟨a, p, ?_, hj⟩
  show p ∈ P.sat (I.substEnv σ.lift.lift ((δ, I.ofName l), a))
  rw [I.substEnv_lift, I.substEnv_lift]
  exact hp

theorem CJudg.SubstImage.proof_reg {Ty : CJudg T 𝓔 → Prop} {Γ Δ : Ctx S} {μ : Mode} {l : S.LTy}
    {L : LTyR T.parts Γ l} {r : CTm T Γ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ} (σ : Subst Γ Δ)
    (h : Ty (.reg μ L r P ε)) :
    CJudg.SubstImage Ty (.reg μ (L.substS σ) (r.subst σ) (P.substS σ) (𝓔.subst σ ε)) :=
  CJudg.SubstImage.mk (j := .reg μ L r P ε) σ h

theorem Tm.proof_subst_lift_lift_sz {Γ Δ : Ctx S} {A B : S.Ty} (σ : Subst Γ Δ) :
    Tm.subst (σ.lift (A := A)).lift (.var (.s .z) : Tm S .pure (B :: A :: Γ) A) = .var (.s .z) :=
  Tm.up_pure _

/-- The substitution goes into the two sides of a law. -/
local macro "law_subst" : tactic =>
  `(tactic| simp only [CTm.subst, CTm.subst_wk, CTm.subst_subst₁, CTm.proof_subst_ren_swap,
      CTm.proof_subst_ren_wk_lift, Assn.proof_substS_ren_wk_lift, CTm.proof_subst_havoc, Tm.subst_wk,
      Tm.subst_lift_z, Tm.proof_subst_lift_lift_sz, csubst])

theorem CLaw.proof_substClosed (hAx : CAx.SubstClosed Ax) : CLaw.SubstClosed 𝓔 Ax := by
  intro Ty b Γ Δ l L r r' P σ h
  cases h with
  | ax h => exact .ax (hAx σ h)
  | commuteRo =>
    rename_i hro₁ hro₂ r h₁ h₂
    have h₁' := CJudg.SubstImage.proof_reg σ h₁
    have h₂' := CJudg.SubstImage.proof_reg σ h₂
    simp only [csubst] at h₁' h₂'
    law_subst
    exact .commuteRo _ h₁' ((𝓔.pred_subst _ _ _).2 hro₁) h₂' ((𝓔.pred_subst _ _ _).2 hro₂)
  | _ =>
    law_subst
    rule_by_tag SSA.Ref.CLaw <;> first
      | assumption
      | exact Assn.Entails.substS ‹_› _
      | exact Assn.Avail.substS ‹_› _
      | exact Assn.AvailNu.proof_substS ‹_› _
      | exact CTm.Local.proof_subst ‹_› _
      | exact (𝓔.pred_subst _ _ _).2 ‹_›
      | (intro δ; rw [RTm.fam_substS]; apply_assumption)
      | (intro δ; rw [← Assn.substS_wk, RTm.fam_substS]; apply_assumption)
      | (have h := Assn.Entails.substS ‹Assn.Entails _ _› σ
         simp only [csubst] at h
         exact h)
      | (have h := CJudg.SubstImage.proof_reg σ ‹Ty _›
         first | exact h | (simp only [csubst] at h; exact h))

end Ref

end SSA
