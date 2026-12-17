module

public import Silmaril.SSA.KrishnaswamiLift.Generic.Defs
public import Silmaril.SSA.KrishnaswamiStep2.Conc.MetaLaw.Thms
public import Silmaril.SSA.KrishnaswamiPartialRo.Conc.MetaFrame.Thms
import Silmaril.Proofs.SSA.KrishnaswamiLift.Generic.MetaLaw

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/MetaLaw.lean
   Revision 2cf150eaba886f3be0bd3ebb420418dd3dac3aef. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.V2cf150ea.Ref

open Designated Designated.Ref Nom SepAlg
open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Specified.Ref (OpSpecs)
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {T : ThrModel I 𝒩} {𝓔 : CEffAlg T} {𝒪 : OpSpecs T} {Ax : CAx T}
  {Γ : Ctx S}
      {ξ : Comp Γ}

/-- A judgement of `Ty` is one of `Ty` beside a frame: the empty one. -/
theorem CJudg.FrameImage.of {Ty : CJudg T 𝓔 → Prop} {j : CJudg T 𝓔} (h : Ty j) :
    Vff77e904.Ref.CJudg.FrameImage Ty j :=
  Proofs.CJudg.FrameImage.of h

/-- A typing of a region beside a frame, as an image. -/
theorem CJudg.FrameImage.reg {Ty : CJudg T 𝓔 → Prop} {μ : Mode} {l : S.LTy}
    {L : LTyR T.parts Γ l} {r : CTm T Γ ξ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ} (F : CAssn T Γ)
    (h : Ty (.reg μ L r P ε)) : Vff77e904.Ref.CJudg.FrameImage Ty (.reg μ (L.star F) r (P.star F) ε) :=
  Proofs.CJudg.FrameImage.reg F h

/-- The laws are closed under frame, when the axioms are. -/
theorem CLaw.frameClosed (hAx : CAx.FrameClosed Ax) : Vff77e904.Ref.CLaw.FrameClosed 𝓔 Ax :=
  Proofs.CLaw.frameClosed hAx

/-- **(S5) Frame is admissible**, for typing and for equations: a derivable judgement is derivable
without the rules `frame`, if the axioms are closed under frame and the model has (W1), which the
rule `fix-unif` for names asks (`CTm.KeepsNames.star`). -/
theorem cDer_iff_noFrame' (hAx : CAx.FrameClosed Ax) (hW1 : NomSepAlg.W1 𝔸 W) {j : CJudg T 𝓔} :
    CDer 𝒪 𝓔 Ax j ↔ CDerOn 𝒪 𝓔 Ax
      (fun _ c => c ≠ .frameReg ∧ c ≠ .frameLab ∧ c ≠ .eqFrameReg ∧ c ≠ .eqFrameLab) j :=
  V60339516.Ref.cDer_iff_noFrame (CLaw.frameClosed hAx) hW1

/-- **(S3) Substitution of values**, for typing and for equations: a derivable judgement is
derivable after a substitution, if the axioms are closed under substitution. -/
theorem CDer.subst' (hAx : CAx.SubstClosed Ax) {j : CJudg T 𝓔} (h : CDer 𝒪 𝓔 Ax j)
    {Δ : Ctx S} {ζ : Comp Δ} (σ : MSubst j.mark ζ) : CDer 𝒪 𝓔 Ax (j.subst σ) :=
  h.subst (Vff77e904.Ref.CLaw.substClosed hAx) σ

/-- **(S2) Weakening**, for typing and for equations, if the axioms are closed under
substitution. -/
theorem CDer.wk' (hAx : CAx.SubstClosed Ax) {j : CJudg T 𝓔} (h : CDer 𝒪 𝓔 Ax j) (A : S.Ty) :
    CDer 𝒪 𝓔 Ax (j.wk A) :=
  h.wk (Vff77e904.Ref.CLaw.substClosed hAx) A

end SSA.V2cf150ea.Ref

namespace SSA.V60339516.Ref.CDer
export SSA.V2cf150ea.Ref.CDer (subst' wk')
end SSA.V60339516.Ref.CDer
