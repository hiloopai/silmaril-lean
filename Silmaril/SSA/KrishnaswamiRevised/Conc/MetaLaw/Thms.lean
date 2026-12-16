module

public import Silmaril.SSA.Krishnaswami.Conc.MetaLaw.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.MetaFrame.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRevised.Conc.MetaLaw

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaLaw.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {𝓔 : CEffAlgRev T} {Sg : Specs I} {Ax : CAx T} {Γ : Ctx S}

/-- A judgement of `Ty` is one of `Ty` beside a frame: the empty one. -/
theorem CJudgRev.FrameImage.of {Ty : CJudgRev T 𝓔 → Prop} {j : CJudgRev T 𝓔} (h : Ty j) :
    CJudgRev.FrameImage Ty j :=
  CJudgRev.FrameImage.proof_of h

/-- A typing of a region beside a frame, as an image. -/
theorem CJudgRev.FrameImage.reg {Ty : CJudgRev T 𝓔 → Prop} {μ : Mode} {l : S.LTy}
    {L : LTyR T.parts Γ l} {r : CTm T Γ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ} (F : CAssn T Γ)
    (h : Ty (.reg μ L r P ε)) : CJudgRev.FrameImage Ty (.reg μ (L.star F) r (P.star F) ε) :=
  CJudgRev.FrameImage.proof_reg F h

/-- The laws are closed under frame, when the axioms are. -/
theorem CLawRev.frameClosed (hAx : CAx.FrameClosed Ax) : CLawRev.FrameClosed 𝓔 Ax :=
  CLawRev.proof_frameClosed hAx

/-- **(S5) Frame is admissible**, for typing and for equations: a derivable judgement is derivable
without the rules `frame`, if the axioms are closed under frame. -/
theorem cDer_iff_noFrame'Rev (hAx : CAx.FrameClosed Ax) {j : CJudgRev T 𝓔} :
    CDerRev Sg 𝓔 Ax j ↔ CDerOnRev Sg 𝓔 Ax
      (fun c => c ≠ .frameReg ∧ c ≠ .frameLab ∧ c ≠ .eqFrameReg ∧ c ≠ .eqFrameLab) j :=
  cDer_iff_noFrameRev (CLawRev.frameClosed hAx)

/-- A typing of a region after a substitution, as an image. -/
theorem CJudgRev.SubstImage.reg {Ty : CJudgRev T 𝓔 → Prop} {Γ Δ : Ctx S} {μ : Mode} {l : S.LTy}
    {L : LTyR T.parts Γ l} {r : CTm T Γ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ} (σ : Subst Γ Δ)
    (h : Ty (.reg μ L r P ε)) :
    CJudgRev.SubstImage Ty (.reg μ (L.substS σ) (r.subst σ) (P.substS σ) (𝓔.subst σ ε)) :=
  CJudgRev.SubstImage.proof_reg σ h

/-- The laws are closed under substitution, when the axioms are. -/
theorem CLawRev.substClosed (hAx : CAx.SubstClosed Ax) : CLawRev.SubstClosed 𝓔 Ax :=
  CLawRev.proof_substClosed hAx

/-- **(S3) Substitution of values**, for typing and for equations: a derivable judgement is
derivable after a substitution, if the axioms are closed under substitution. -/
theorem CDerRev.subst' (hAx : CAx.SubstClosed Ax) {j : CJudgRev T 𝓔} (h : CDerRev Sg 𝓔 Ax j)
    {Δ : Ctx S} (σ : Subst j.ctx Δ) : CDerRev Sg 𝓔 Ax (j.subst σ) :=
  h.subst (CLawRev.substClosed hAx) σ

/-- **(S2) Weakening**, for typing and for equations, if the axioms are closed under
substitution. -/
theorem CDerRev.wk' (hAx : CAx.SubstClosed Ax) {j : CJudgRev T 𝓔} (h : CDerRev Sg 𝓔 Ax j) (A : S.Ty) :
    CDerRev Sg 𝓔 Ax (j.wk A) :=
  h.wk (CLawRev.substClosed hAx) A

end Ref

end SSA
