module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.MetaFrame.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.MetaStar.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.MetaRules.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaFrame.lean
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

/-- `J ∗ F`: the frame beside the stoup type and the type. -/
noncomputable def CJudg9BA.star : (j : CJudg9BA T 𝓔) → CAssnD16 T j.ctx → CJudg9BA T 𝓔
  | .reg μ L r P ε, F => .reg μ (L.star F) r (P.star F) ε
  | .lab μ L t M, F => .lab μ (L.star F) t (M.star F)
  | .eqReg b L r r' P, F => .eqReg b (L.star F) r r' (P.star F)
  | .eqLab b L t t' M, F => .eqLab b (L.star F) t t' (M.star F)

/-- The judgements of `Ty` beside a frame. -/
inductive CJudg9BA.FrameImage (Ty : CJudg9BA T 𝓔 → Prop) : CJudg9BA T 𝓔 → Prop
  | mk {j : CJudg9BA T 𝓔} (F : CAssnD16 T j.ctx) : Ty j → FrameImage Ty (j.star F)

/-- The laws are closed under frame: an instance of a law beside a frame is an instance of the law,
given the typings that the law has as premises beside frames. -/
def CLaw9BA.FrameClosed (𝓔 : CEffAlg9BA T) (Ax : CAx9BA T) : Prop :=
  ∀ {Ty : CJudg9BA T 𝓔 → Prop} {b : Bool} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l}
    {r r' : CTm9BA T Γ ξ l .reg} {P : CAssnD16 T Γ} (F : CAssnD16 T Γ), CLaw9BA 𝓔 Ax Ty b L r r' P →
    CLaw9BA 𝓔 Ax (CJudg9BA.FrameImage Ty) b (L.star F) r r' (P.star F)

/-- What (S5) says of a judgement: it is derivable beside every frame, with the rules `R`. -/
def CJudg9BA.FrameOK (Sg : SpecsD16 I) (Ax : CAx9BA T) (R : Bool → CRuleD16 → Prop) : CJudg9BA T 𝓔 → Prop
  | .reg (Γ := Γ) μ L r P ε => ∀ F : CAssnD16 T Γ, CDerOn9BA Sg 𝓔 Ax R (.reg μ (L.star F) r (P.star F) ε)
  | .lab (Γ := Γ) μ L t M => ∀ F : CAssnD16 T Γ, CDerOn9BA Sg 𝓔 Ax R (.lab μ (L.star F) t (M.star F))
  | .eqReg (Γ := Γ) b L r r' P => ∀ F : CAssnD16 T Γ,
      CDerOn9BA Sg 𝓔 Ax R (.eqReg b (L.star F) r r' (P.star F))
  | .eqLab (Γ := Γ) b L t t' M => ∀ F : CAssnD16 T Γ,
      CDerOn9BA Sg 𝓔 Ax R (.eqLab b (L.star F) t t' (M.star F))

/-- What (S5) says of a judgement, in one form for the four. -/
theorem CJudg9BA.FrameOK.apply {R : Bool → CRuleD16 → Prop} {j : CJudg9BA T 𝓔} (h : j.FrameOK Sg Ax R)
    (F : CAssnD16 T j.ctx) : CDerOn9BA Sg 𝓔 Ax R (j.star F) := by
  cases j <;> exact h F

end Ref

end SSA
