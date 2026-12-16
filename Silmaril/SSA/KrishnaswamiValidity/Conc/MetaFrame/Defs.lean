module

public import Silmaril.SSA.Krishnaswami9BA.Conc.MetaFrame.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Conc.MetaStar.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/MetaFrame.lean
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

/-- `J ∗ F`: the frame beside the stoup type and the type. -/
noncomputable def Graded.CJudg.star : (j : Graded.CJudg T 𝓔) → CAssnD16 T j.ctx → Graded.CJudg T 𝓔
  | .reg μ L r P ε, F => .reg μ (L.star F) r (P.star F) ε
  | .lab μ L t M, F => .lab μ (L.star F) t (M.star F)
  | .eqReg b L r r' P, F => .eqReg b (L.star F) r r' (P.star F)
  | .eqLab b L t t' M, F => .eqLab b (L.star F) t t' (M.star F)

/-- The judgements of `Ty` beside a frame. -/
inductive Graded.CJudg.FrameImage (Ty : Graded.CJudg T 𝓔 → Prop) : Graded.CJudg T 𝓔 → Prop
  | mk {j : Graded.CJudg T 𝓔} (F : CAssnD16 T j.ctx) : Ty j → FrameImage Ty (j.star F)

/-- The laws are closed under frame: an instance of a law beside a frame is an instance of the law,
given the typings that the law has as premises beside frames. -/
def Graded.CLaw.FrameClosed (𝓔 : Graded.CEffAlg T) (Ax : CAx9BA T) : Prop :=
  ∀ {Ty : Graded.CJudg T 𝓔 → Prop} {b : Bool} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l}
    {r r' : CTm9BA T Γ ξ l .reg} {P : CAssnD16 T Γ} (F : CAssnD16 T Γ), Graded.CLaw 𝓔 Ax Ty b L r r' P →
    Graded.CLaw 𝓔 Ax (Graded.CJudg.FrameImage Ty) b (L.star F) r r' (P.star F)

/-- What (S5) says of a judgement: it is derivable beside every frame, with the rules `R`. -/
def Graded.CJudg.FrameOK (Sg : SpecsD16 I) (Ax : CAx9BA T) (R : Bool → CRuleD16 → Prop) : Graded.CJudg T 𝓔 → Prop
  | .reg (Γ := Γ) μ L r P ε => ∀ F : CAssnD16 T Γ, Graded.CDerOn Sg 𝓔 Ax R (.reg μ (L.star F) r (P.star F) ε)
  | .lab (Γ := Γ) μ L t M => ∀ F : CAssnD16 T Γ, Graded.CDerOn Sg 𝓔 Ax R (.lab μ (L.star F) t (M.star F))
  | .eqReg (Γ := Γ) b L r r' P => ∀ F : CAssnD16 T Γ,
      Graded.CDerOn Sg 𝓔 Ax R (.eqReg b (L.star F) r r' (P.star F))
  | .eqLab (Γ := Γ) b L t t' M => ∀ F : CAssnD16 T Γ,
      Graded.CDerOn Sg 𝓔 Ax R (.eqLab b (L.star F) t t' (M.star F))

/-- What (S5) says of a judgement, in one form for the four. -/
theorem Graded.CJudg.FrameOK.apply {R : Bool → CRuleD16 → Prop} {j : Graded.CJudg T 𝓔} (h : j.FrameOK Sg Ax R)
    (F : CAssnD16 T j.ctx) : Graded.CDerOn Sg 𝓔 Ax R (j.star F) := by
  cases j <;> exact h F

end Ref

end SSA
