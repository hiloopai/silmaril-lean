module

public import Silmaril.SSA.KrishnaswamiEqEffect.Generic.Calculus.Conc.MetaFrame.Thms
public import Silmaril.SSA.KrishnaswamiLift.Generic.MetaLaw.Thms

/-!
Neel Krishnaswami, *ssa-v2*, `lean/SSA/Generic/Calculus/Conc/MetaLaw.lean`
at `a743ddf418004dd17b504a146be59e99a84b64d5`. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.Va743ddf4

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Ref (CRuleD16)
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {T : ThrModel I 𝒩} {𝓔 : CEffAlg T} {𝒪 : Specified.Ref.OpSpecs T} {Ax : CAx T}
  {Γ : Ctx S}
      {ξ : Comp Γ}

theorem CDer.subst' (hAx : CAx.SubstClosed Ax) {j : CJudg T 𝓔} (h : CDer 𝒪 𝓔 Ax j)
    {Δ : Ctx S} {ζ : Comp Δ} (σ : MSubst j.mark ζ) : CDer 𝒪 𝓔 Ax (j.subst σ) :=
  h.subst (Vff77e904.Ref.CLaw.substClosed hAx) σ

theorem CDer.wk' (hAx : CAx.SubstClosed Ax) {j : CJudg T 𝓔} (h : CDer 𝒪 𝓔 Ax j) (A : S.Ty) :
    CDer 𝒪 𝓔 Ax (j.wk A) :=
  h.wk (Vff77e904.Ref.CLaw.substClosed hAx) A

theorem cDer_iff_noFrame' (hAx : CAx.FrameClosed Ax) (hW1 : NomSepAlg.W1 𝔸 W) {j : CJudg T 𝓔} :
    CDer 𝒪 𝓔 Ax j ↔ CDerOn 𝒪 𝓔 Ax
      (fun _ c => c ≠ .frameReg ∧ c ≠ .frameLab ∧ c ≠ .eqFrameReg ∧ c ≠ .eqFrameLab) j :=
  cDer_iff_noFrame (V2cf150ea.Ref.CLaw.frameClosed hAx) hW1

end Ref

end SSA.Va743ddf4
