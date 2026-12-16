module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.MetaLaw.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.MetaFrame.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaLaw.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

noncomputable section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {𝓔 : CEffAlg9BA T} {Sg : SpecsD16 I} {Ax : CAx9BA T} {Γ : Ctx S}
      {ξ : Comp Γ}

/-- The axioms are closed under frame. -/
def CAx9BA.FrameClosed (Ax : CAx9BA T) : Prop :=
  ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {r r' : CTm9BA T Γ ξ l .reg}
      {P : CAssnD16 T Γ}
    (F : CAssnD16 T Γ), Ax L r r' P → Ax (L.star F) r r' (P.star F)

/-- A judgement of `Ty` is one of `Ty` beside a frame: the empty one. -/
theorem CJudg9BA.FrameImage.of {Ty : CJudg9BA T 𝓔 → Prop} {j : CJudg9BA T 𝓔} (h : Ty j) :
    CJudg9BA.FrameImage Ty j := by
  have h' := CJudg9BA.FrameImage.mk (AssnD16.emp : CAssnD16 T j.ctx) h
  rwa [CJudg9BA.star_emp] at h'

/-- A typing of a region beside a frame, as an image. -/
theorem CJudg9BA.FrameImage.reg {Ty : CJudg9BA T 𝓔 → Prop} {μ : Mode} {l : S.LTy}
    {L : LTyRD16 T.parts Γ l} {r : CTm9BA T Γ ξ l .reg} {P : CAssnD16 T Γ} {ε : 𝓔.E Γ} (F : CAssnD16 T Γ)
    (h : Ty (.reg μ L r P ε)) : CJudg9BA.FrameImage Ty (.reg μ (L.star F) r (P.star F) ε) :=
  CJudg9BA.FrameImage.mk (j := .reg μ L r P ε) F h

/-! ### Substitution -/

/-- The axioms are closed under substitution. -/
def CAx9BA.SubstClosed (Ax : CAx9BA T) : Prop :=
  ∀ {Γ Δ : Ctx S} {ξ : Comp Γ} {ζ : Comp Δ} {l : S.LTy} {L : LTyRD16 T.parts Γ l}
    {r r' : CTm9BA T Γ ξ l .reg} {P : CAssnD16 T Γ} (σ : MSubst ξ ζ),
    Ax L r r' P → Ax (L.substS σ.all) (r.subst σ) (r'.subst σ) (P.substS σ.all)

end Ref

end SSA
