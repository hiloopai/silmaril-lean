module

public import Silmaril.SSA.KrishnaswamiStageOps.Conc.MetaLaw.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.Conc.MetaFrame.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRunOrder.Conc.MetaLaw

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/MetaLaw.lean
   Revision aec6fb553e800aebde68380dab7b86ef6da49fba. See docs/ssa/ssa-v2/krishnaswami-run-order.md. -/

@[expose] public section

namespace SSA.RunOrder

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Specified.Ref (OpSpecs)

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {T : ThrModel I 𝒩} {𝓔 : CEffAlg T} {Sg : OpSpecs T} {Ax : CAx T}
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

end Ref

end SSA.RunOrder
