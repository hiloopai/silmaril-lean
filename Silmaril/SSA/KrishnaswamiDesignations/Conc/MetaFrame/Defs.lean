module

public import Silmaril.SSA.KrishnaswamiValidity.Conc.MetaFrame.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.MetaStar.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/MetaFrame.lean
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

/-- `J ∗ F`: the frame beside the stoup type and the type. -/
noncomputable def CJudg.star : (j : CJudg T 𝓔) → CAssn T j.ctx → CJudg T 𝓔
  | .reg μ L r P ε, F => .reg μ (L.star F) r (P.star F) ε
  | .lab μ L t M, F => .lab μ (L.star F) t (M.star F)
  | .eqReg b L r r' P, F => .eqReg b (L.star F) r r' (P.star F)
  | .eqLab b L t t' M, F => .eqLab b (L.star F) t t' (M.star F)

/-- The judgements of `Ty` beside a frame. -/
inductive CJudg.FrameImage (Ty : CJudg T 𝓔 → Prop) : CJudg T 𝓔 → Prop
  | mk {j : CJudg T 𝓔} (F : CAssn T j.ctx) : Ty j → FrameImage Ty (j.star F)

/-- The laws are closed under frame: an instance of a law beside a frame is an instance of the law,
given the typings that the law has as premises beside frames. -/
def CLaw.FrameClosed (𝓔 : CEffAlg T) (Ax : CAx T) : Prop :=
  ∀ {Ty : CJudg T 𝓔 → Prop} {b : Bool} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l}
    {r r' : CTm T Γ ξ l .reg} {P : CAssn T Γ} (F : CAssn T Γ), CLaw 𝓔 Ax Ty b L r r' P →
    CLaw 𝓔 Ax (CJudg.FrameImage Ty) b (L.star F) r r' (P.star F)

/-- What (S5) says of a judgement: it is derivable beside every frame, with the rules `R`. -/
def CJudg.FrameOK (Sg : Specs I) (Ax : CAx T) (R : Bool → CRuleD16 → Prop) : CJudg T 𝓔 → Prop
  | .reg (Γ := Γ) μ L r P ε => ∀ F : CAssn T Γ, CDerOn Sg 𝓔 Ax R (.reg μ (L.star F) r (P.star F) ε)
  | .lab (Γ := Γ) μ L t M => ∀ F : CAssn T Γ, CDerOn Sg 𝓔 Ax R (.lab μ (L.star F) t (M.star F))
  | .eqReg (Γ := Γ) b L r r' P => ∀ F : CAssn T Γ,
      CDerOn Sg 𝓔 Ax R (.eqReg b (L.star F) r r' (P.star F))
  | .eqLab (Γ := Γ) b L t t' M => ∀ F : CAssn T Γ,
      CDerOn Sg 𝓔 Ax R (.eqLab b (L.star F) t t' (M.star F))

/-- What (S5) says of a judgement, in one form for the four. -/
theorem CJudg.FrameOK.apply {R : Bool → CRuleD16 → Prop} {j : CJudg T 𝓔} (h : j.FrameOK Sg Ax R)
    (F : CAssn T j.ctx) : CDerOn Sg 𝓔 Ax R (j.star F) := by
  cases j <;> exact h F

end Ref

end SSA.Designated
