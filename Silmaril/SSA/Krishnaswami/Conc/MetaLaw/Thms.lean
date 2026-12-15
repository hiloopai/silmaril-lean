module

public import Silmaril.SSA.Krishnaswami.Conc.MetaLaw.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Conc.MetaLaw

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaLaw.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {𝓔 : CEffAlg T} {Sg : Specs I} {Ax : CAx T} {Γ : Ctx S}

/-- The laws are closed under frame, when the axioms are. -/
theorem CLaw.frameClosed (hAx : CAx.FrameClosed Ax) : CLaw.FrameClosed 𝓔 Ax :=
  CLaw.proof_frameClosed hAx

/-- **(S5) Frame is admissible**, for typing and for equations: a derivable judgement is derivable
without the rules `frame`, if the axioms are closed under frame. -/
theorem cDer_iff_noFrame' (hAx : CAx.FrameClosed Ax) {j : CJudg T 𝓔} :
    CDer Sg 𝓔 Ax j ↔ CDerOn Sg 𝓔 Ax
      (fun c => c ≠ .frameReg ∧ c ≠ .frameLab ∧ c ≠ .eqFrameReg ∧ c ≠ .eqFrameLab) j :=
  cDer_iff_noFrame (CLaw.frameClosed hAx)

/-- A weakened value after a renaming that keeps the old variables. -/
theorem Tm.wk_wk_subst_ofRen {Γ : Ctx S} {A B A' B' C : S.Ty} (a : Tm S .pure Γ C)
    (ρ : Ren (B :: A :: Γ) (B' :: A' :: Γ)) (hρ : ∀ D (y : Var Γ D), ρ (.s (.s y)) = .s (.s y)) :
    Tm.subst (Subst.ofRen ρ) a.wk.wk = a.wk.wk :=
  Tm.proof_wk_wk_subst_ofRen a ρ hρ

/-- The exchange of the two newest variables commutes with a substitution under them. -/
theorem Subst.swap_comp_lift {Γ Δ : Ctx S} {A B : S.Ty} (σ : Subst Γ Δ) :
    (Subst.ofRen (Ren.swap (A := A) (B := B))).comp σ.lift.lift =
      σ.lift.lift.comp (Subst.ofRen Ren.swap) :=
  Subst.proof_swap_comp_lift σ

/-- The weakening under the newest variable commutes with a substitution. -/
theorem Subst.wk_lift_comp_lift {Γ Δ : Ctx S} {A B : S.Ty} (σ : Subst Γ Δ) :
    (Subst.ofRen (Ren.wk (A := A)).lift).comp σ.lift.lift =
      (σ.lift (A := B)).comp (Subst.ofRen Ren.wk.lift) :=
  Subst.proof_wk_lift_comp_lift σ

theorem CTm.subst_ren_swap {Γ Δ : Ctx S} {l : S.LTy} {P : S.CTy} {A B : S.Ty}
    (r : CTm T (B :: A :: Γ) l P) (σ : Subst Γ Δ) :
    (r.ren Ren.swap).subst σ.lift.lift = (r.subst σ.lift.lift).ren Ren.swap :=
  CTm.proof_subst_ren_swap r σ

theorem CTm.subst_ren_wk_lift {Γ Δ : Ctx S} {l : S.LTy} {P : S.CTy} {A B : S.Ty}
    (r : CTm T (B :: Γ) l P) (σ : Subst Γ Δ) :
    (r.ren (Ren.wk (A := A)).lift).subst σ.lift.lift = (r.subst σ.lift).ren Ren.wk.lift :=
  CTm.proof_subst_ren_wk_lift r σ

theorem Assn.substS_ren_wk_lift {Γ Δ : Ctx S} {A B : S.Ty} (Q : Assn I (B :: Γ))
    (σ : Subst Γ Δ) :
    (Q.ren (Ren.wk (A := A)).lift).substS σ.lift.lift = (Q.substS σ.lift).ren Ren.wk.lift :=
  Assn.proof_substS_ren_wk_lift Q σ

theorem CTm.subst_havoc {Γ Δ : Ctx S} {l : S.LTy} (Q : Assn I Γ) (r : CTm T Γ l .reg)
    (σ : Subst Γ Δ) : (CTm.havoc Q r).subst σ = CTm.havoc (Q.substS σ) (r.subst σ) :=
  CTm.proof_subst_havoc Q r σ

/-- A local term is local after a substitution. -/
theorem CTm.Local.subst {Γ Δ : Ctx S} {l : S.LTy} {P : S.CTy} {r : CTm T Γ l P}
    (h : r.Local) (σ : Subst Γ Δ) : (r.subst σ).Local :=
  CTm.Local.proof_subst h σ

theorem Assn.AvailNu.substS {Γ Δ : Ctx S} {A : S.Ty} {P : Assn I (A :: .base I.loc :: Γ)}
    (h : P.AvailNu) (σ : Subst Γ Δ) : (P.substS σ.lift.lift).AvailNu :=
  Assn.AvailNu.proof_substS h σ

/-- A typing of a region after a substitution, as an image. -/
theorem CJudg.SubstImage.reg {Ty : CJudg T 𝓔 → Prop} {Γ Δ : Ctx S} {μ : Mode} {l : S.LTy}
    {L : LTyR T.parts Γ l} {r : CTm T Γ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ} (σ : Subst Γ Δ)
    (h : Ty (.reg μ L r P ε)) :
    CJudg.SubstImage Ty (.reg μ (L.substS σ) (r.subst σ) (P.substS σ) (𝓔.subst σ ε)) :=
  CJudg.SubstImage.proof_reg σ h

theorem Tm.subst_lift_lift_sz {Γ Δ : Ctx S} {A B : S.Ty} (σ : Subst Γ Δ) :
    Tm.subst (σ.lift (A := A)).lift (.var (.s .z) : Tm S .pure (B :: A :: Γ) A) = .var (.s .z) :=
  Tm.proof_subst_lift_lift_sz σ

/-- The laws are closed under substitution, when the axioms are. -/
theorem CLaw.substClosed (hAx : CAx.SubstClosed Ax) : CLaw.SubstClosed 𝓔 Ax :=
  CLaw.proof_substClosed hAx

/-- **(S3) Substitution of values**, for typing and for equations: a derivable judgement is
derivable after a substitution, if the axioms are closed under substitution. -/
theorem CDer.subst' (hAx : CAx.SubstClosed Ax) {j : CJudg T 𝓔} (h : CDer Sg 𝓔 Ax j)
    {Δ : Ctx S} (σ : Subst j.ctx Δ) : CDer Sg 𝓔 Ax (j.subst σ) :=
  h.subst (CLaw.substClosed hAx) σ

/-- **(S2) Weakening**, for typing and for equations, if the axioms are closed under
substitution. -/
theorem CDer.wk' (hAx : CAx.SubstClosed Ax) {j : CJudg T 𝓔} (h : CDer Sg 𝓔 Ax j) (A : S.Ty) :
    CDer Sg 𝓔 Ax (j.wk A) :=
  h.wk (CLaw.substClosed hAx) A

/-- With no axiom, the axioms are closed under substitution and under frame. -/
theorem CAx.substClosed_empty : CAx.SubstClosed (T := T) (fun _ _ _ _ => False) :=
  fun _ h => h

theorem CAx.frameClosed_empty : CAx.FrameClosed (T := T) (fun _ _ _ _ => False) :=
  fun _ h => h

end Ref

end SSA
