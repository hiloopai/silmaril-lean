module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.MetaLaw.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDesignations.Conc.MetaLaw

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/MetaLaw.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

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

/-- The laws are closed under frame, when the axioms are. -/
theorem CLaw.frameClosed (hAx : CAx.FrameClosed Ax) : CLaw.FrameClosed 𝓔 Ax :=
  CLaw.proof_frameClosed hAx

/-- **(S5) Frame is admissible**, for typing and for equations: a derivable judgement is derivable
without the rules `frame`, if the axioms are closed under frame and the model has (W1), which the
rule `fix-unif` for names asks (`CTm.KeepsNames.star`). -/
theorem cDer_iff_noFrame' (hAx : CAx.FrameClosed Ax) (hW1 : NomSepAlg.W1 𝔸 W) {j : CJudg T 𝓔} :
    CDer Sg 𝓔 Ax j ↔ CDerOn Sg 𝓔 Ax
      (fun _ c => c ≠ .frameReg ∧ c ≠ .frameLab ∧ c ≠ .eqFrameReg ∧ c ≠ .eqFrameLab) j :=
  cDer_iff_noFrame (CLaw.frameClosed hAx) hW1

/-- A local term is local after a substitution. -/
theorem CTm.Local.subst {Γ Δ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {P : S.CTy} {r : CTm T Γ ξ l P}
    (h : r.Local) {ζ : Comp Δ} (σ : MSubst ξ ζ) : (r.subst σ).Local :=
  CTm.Local.proof_subst h σ

/-- A typing of a region after a substitution, as an image. -/
theorem CJudg.SubstImage.reg {Ty : CJudg T 𝓔 → Prop} {Γ Δ : Ctx S} {ζ : Comp Δ} {ξ : Comp Γ}
    {μ : Mode} {l : S.LTy}
    {L : LTyR T.parts Γ l} {r : CTm T Γ ξ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ} (σ : MSubst ξ ζ)
    (h : Ty (.reg μ L r P ε)) :
    CJudg.SubstImage Ty (.reg μ (L.substS σ.all) (r.subst σ) (P.substS σ.all) (𝓔.subst σ.all ε)) :=
  CJudg.SubstImage.proof_reg σ h

/-- The laws are closed under substitution, when the axioms are. -/
theorem CLaw.substClosed (hAx : CAx.SubstClosed Ax) : CLaw.SubstClosed 𝓔 Ax :=
  CLaw.proof_substClosed hAx

/-- **(S3) Substitution of values**, for typing and for equations: a derivable judgement is
derivable after a substitution, if the axioms are closed under substitution. -/
theorem CDer.subst' (hAx : CAx.SubstClosed Ax) {j : CJudg T 𝓔} (h : CDer Sg 𝓔 Ax j)
    {Δ : Ctx S} {ζ : Comp Δ} (σ : MSubst j.mark ζ) : CDer Sg 𝓔 Ax (j.subst σ) :=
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

end SSA.Designated
