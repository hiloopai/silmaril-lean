module

public import Silmaril.SSA.Krishnaswami9BA.Conc.MetaLaw.Defs
import Silmaril.Proofs.SSA.Krishnaswami9BA.Conc.MetaLaw

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaLaw.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {𝓔 : CEffAlg9BA T} {Sg : SpecsD16 I} {Ax : CAx9BA T} {Γ : Ctx S}
      {ξ : Comp Γ}

/-- The laws are closed under frame, when the axioms are. -/
theorem CLaw9BA.frameClosed (hAx : CAx9BA.FrameClosed Ax) : CLaw9BA.FrameClosed 𝓔 Ax :=
  CLaw9BA.proof_frameClosed hAx

/-- **(S5) Frame is admissible**, for typing and for equations: a derivable judgement is derivable
without the rules `frame`, if the axioms are closed under frame and the model has (W1), which the
rule `fix-unif` for names asks (`CTm.KeepsNames.star`). -/
theorem cDer_iff_noFrame'9BA (hAx : CAx9BA.FrameClosed Ax) (hW1 : NomSepAlg.W1 𝔸 W) {j : CJudg9BA T 𝓔} :
    CDer9BA Sg 𝓔 Ax j ↔ CDerOn9BA Sg 𝓔 Ax
      (fun _ c => c ≠ .frameReg ∧ c ≠ .frameLab ∧ c ≠ .eqFrameReg ∧ c ≠ .eqFrameLab) j :=
  cDer_iff_noFrame9BA (CLaw9BA.frameClosed hAx) hW1

/-- The exchange of the two newest variables commutes with a marked substitution under them. -/
theorem MSubst.swap_comp_lift {Γ Δ : Ctx S} {ξ : Comp Γ} {ζ : Comp Δ} {A B : S.Ty}
    (σ : MSubst ξ ζ) :
    (MSubst.ofRen (MRen.swap9BA (A := A) (B := B))).comp σ.liftC.liftC =
      σ.liftC.liftC.comp (MSubst.ofRen MRen.swap9BA) :=
  MSubst.proof_swap_comp_lift σ

/-- The weakening under the newest variable commutes with a marked substitution. -/
theorem MSubst.wk_lift_comp_lift {Γ Δ : Ctx S} {ξ : Comp Γ} {ζ : Comp Δ} {A B : S.Ty}
    (σ : MSubst ξ ζ) :
    (MSubst.ofRen (MRen.wkC (A := A)).liftC).comp σ.liftC.liftC =
      (σ.liftC (A := B)).comp (MSubst.ofRen MRen.wkC.liftC) :=
  MSubst.proof_wk_lift_comp_lift σ

theorem CTm9BA.subst_ren_swap {Γ Δ : Ctx S} {ξ : Comp Γ} {ζ : Comp Δ} {l : S.LTy} {P : S.CTy}
    {A B : S.Ty} (r : CTm9BA T (B :: A :: Γ) ξ.c.c l P) (σ : MSubst ξ ζ) :
    (r.ren MRen.swap9BA).subst σ.liftC.liftC = (r.subst σ.liftC.liftC).ren MRen.swap9BA :=
  CTm9BA.proof_subst_ren_swap r σ

theorem CTm9BA.subst_ren_wk_lift {Γ Δ : Ctx S} {ξ : Comp Γ} {ζ : Comp Δ} {l : S.LTy} {P : S.CTy}
    {A B : S.Ty} (r : CTm9BA T (B :: Γ) ξ.c l P) (σ : MSubst ξ ζ) :
    (r.ren (MRen.wkC (A := A)).liftC).subst σ.liftC.liftC =
      (r.subst σ.liftC).ren MRen.wkC.liftC :=
  CTm9BA.proof_subst_ren_wk_lift r σ

/-- A local term is local after a substitution. -/
theorem CTm9BA.Local.subst {Γ Δ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {P : S.CTy} {r : CTm9BA T Γ ξ l P}
    (h : r.Local) {ζ : Comp Δ} (σ : MSubst ξ ζ) : (r.subst σ).Local :=
  CTm9BA.Local.proof_subst h σ

/-- A typing of a region after a substitution, as an image. -/
theorem CJudg9BA.SubstImage.reg {Ty : CJudg9BA T 𝓔 → Prop} {Γ Δ : Ctx S} {ζ : Comp Δ} {ξ : Comp Γ}
    {μ : Mode} {l : S.LTy}
    {L : LTyRD16 T.parts Γ l} {r : CTm9BA T Γ ξ l .reg} {P : CAssnD16 T Γ} {ε : 𝓔.E Γ} (σ : MSubst ξ ζ)
    (h : Ty (.reg μ L r P ε)) :
    CJudg9BA.SubstImage Ty (.reg μ (L.substS σ.all) (r.subst σ) (P.substS σ.all) (𝓔.subst σ.all ε)) :=
  CJudg9BA.SubstImage.proof_reg σ h

/-- The laws are closed under substitution, when the axioms are. -/
theorem CLaw9BA.substClosed (hAx : CAx9BA.SubstClosed Ax) : CLaw9BA.SubstClosed 𝓔 Ax :=
  CLaw9BA.proof_substClosed hAx

/-- **(S3) Substitution of values**, for typing and for equations: a derivable judgement is
derivable after a substitution, if the axioms are closed under substitution. -/
theorem CDer9BA.subst' (hAx : CAx9BA.SubstClosed Ax) {j : CJudg9BA T 𝓔} (h : CDer9BA Sg 𝓔 Ax j)
    {Δ : Ctx S} {ζ : Comp Δ} (σ : MSubst j.mark ζ) : CDer9BA Sg 𝓔 Ax (j.subst σ) :=
  h.subst (CLaw9BA.substClosed hAx) σ

/-- **(S2) Weakening**, for typing and for equations, if the axioms are closed under
substitution. -/
theorem CDer9BA.wk' (hAx : CAx9BA.SubstClosed Ax) {j : CJudg9BA T 𝓔} (h : CDer9BA Sg 𝓔 Ax j) (A : S.Ty) :
    CDer9BA Sg 𝓔 Ax (j.wk A) :=
  h.wk (CLaw9BA.substClosed hAx) A

/-- With no axiom, the axioms are closed under substitution and under frame. -/
theorem CAx9BA.substClosed_empty : CAx9BA.SubstClosed (T := T) (fun _ _ _ _ => False) :=
  fun _ h => h

theorem CAx9BA.frameClosed_empty : CAx9BA.FrameClosed (T := T) (fun _ _ _ _ => False) :=
  fun _ h => h

end Ref

end SSA
