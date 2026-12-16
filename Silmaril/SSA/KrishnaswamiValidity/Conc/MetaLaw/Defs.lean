module

public import Silmaril.SSA.Krishnaswami9BA.Conc.MetaLaw.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Conc.MetaFrame.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/MetaLaw.lean
   Revision 6e048a653d77c3682827cb4f9676d39c2986063a. See docs/ssa/ssa-v2/krishnaswami-validity.md. -/

@[expose] public section

noncomputable section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {𝓔 : Graded.CEffAlg T} {Sg : SpecsD16 I} {Ax : CAx9BA T} {Γ : Ctx S}
      {ξ : Comp Γ}

/-- A judgement of `Ty` is one of `Ty` beside a frame: the empty one. -/
theorem Graded.CJudg.FrameImage.of {Ty : Graded.CJudg T 𝓔 → Prop} {j : Graded.CJudg T 𝓔} (h : Ty j) :
    Graded.CJudg.FrameImage Ty j := by
  have h' := Graded.CJudg.FrameImage.mk (AssnD16.emp : CAssnD16 T j.ctx) h
  rwa [Graded.CJudg.star_emp] at h'

/-- A typing of a region beside a frame, as an image. -/
theorem Graded.CJudg.FrameImage.reg {Ty : Graded.CJudg T 𝓔 → Prop} {μ : Mode} {l : S.LTy}
    {L : LTyRD16 T.parts Γ l} {r : CTm9BA T Γ ξ l .reg} {P : CAssnD16 T Γ} {ε : 𝓔.E Γ} (F : CAssnD16 T Γ)
    (h : Ty (.reg μ L r P ε)) : Graded.CJudg.FrameImage Ty (.reg μ (L.star F) r (P.star F) ε) :=
  Graded.CJudg.FrameImage.mk (j := .reg μ L r P ε) F h

end Ref

end SSA
