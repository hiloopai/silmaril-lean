module

public import Silmaril.SSA.KrishnaswamiValidity.Conc.MetaLaw.Defs
import Silmaril.Proofs.SSA.KrishnaswamiValidity.Conc.MetaLaw

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/MetaLaw.lean
   Revision 6e048a653d77c3682827cb4f9676d39c2986063a. See docs/ssa/ssa-v2/krishnaswami-validity.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {𝓔 : Graded.CEffAlg T} {Sg : SpecsD16 I} {Ax : CAx9BA T} {Γ : Ctx S}
      {ξ : Comp Γ}

/-- The laws are closed under frame, when the axioms are. -/
theorem Graded.CLaw.frameClosed (hAx : CAx9BA.FrameClosed Ax) : Graded.CLaw.FrameClosed 𝓔 Ax :=
  Graded.CLaw.proof_frameClosed hAx

/-- **(S5) Frame is admissible**, for typing and for equations: a derivable judgement is derivable
without the rules `frame`, if the axioms are closed under frame and the model has (W1), which the
rule `fix-unif` for names asks (`CTm.KeepsNames.star`). -/
theorem Graded.cDer_iff_noFrame' (hAx : CAx9BA.FrameClosed Ax) (hW1 : NomSepAlg.W1 𝔸 W) {j : Graded.CJudg T 𝓔} :
    Graded.CDer Sg 𝓔 Ax j ↔ Graded.CDerOn Sg 𝓔 Ax
      (fun _ c => c ≠ .frameReg ∧ c ≠ .frameLab ∧ c ≠ .eqFrameReg ∧ c ≠ .eqFrameLab) j :=
  Graded.cDer_iff_noFrame (Graded.CLaw.frameClosed hAx) hW1

/-- A typing of a region after a substitution, as an image. -/
theorem Graded.CJudg.SubstImage.reg {Ty : Graded.CJudg T 𝓔 → Prop} {Γ Δ : Ctx S} {ζ : Comp Δ} {ξ : Comp Γ}
    {μ : Mode} {l : S.LTy}
    {L : LTyRD16 T.parts Γ l} {r : CTm9BA T Γ ξ l .reg} {P : CAssnD16 T Γ} {ε : 𝓔.E Γ} (σ : MSubst ξ ζ)
    (h : Ty (.reg μ L r P ε)) :
    Graded.CJudg.SubstImage Ty (.reg μ (L.substS σ.all) (r.subst σ) (P.substS σ.all) (𝓔.subst σ.all ε)) :=
  Graded.CJudg.SubstImage.proof_reg σ h

/-- The laws are closed under substitution, when the axioms are. -/
theorem Graded.CLaw.substClosed (hAx : CAx9BA.SubstClosed Ax) : Graded.CLaw.SubstClosed 𝓔 Ax :=
  Graded.CLaw.proof_substClosed hAx

/-- **(S3) Substitution of values**, for typing and for equations: a derivable judgement is
derivable after a substitution, if the axioms are closed under substitution. -/
theorem Graded.CDer.subst' (hAx : CAx9BA.SubstClosed Ax) {j : Graded.CJudg T 𝓔} (h : Graded.CDer Sg 𝓔 Ax j)
    {Δ : Ctx S} {ζ : Comp Δ} (σ : MSubst j.mark ζ) : Graded.CDer Sg 𝓔 Ax (j.subst σ) :=
  h.subst (Graded.CLaw.substClosed hAx) σ

/-- **(S2) Weakening**, for typing and for equations, if the axioms are closed under
substitution. -/
theorem Graded.CDer.wk' (hAx : CAx9BA.SubstClosed Ax) {j : Graded.CJudg T 𝓔} (h : Graded.CDer Sg 𝓔 Ax j) (A : S.Ty) :
    Graded.CDer Sg 𝓔 Ax (j.wk A) :=
  h.wk (Graded.CLaw.substClosed hAx) A

end Ref

end SSA
