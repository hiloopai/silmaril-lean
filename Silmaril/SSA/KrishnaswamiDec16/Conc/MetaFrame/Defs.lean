module

public import Silmaril.SSA.KrishnaswamiRevised.Conc.MetaFrame.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.MetaStar.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.MetaRules.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaFrame.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {𝓔 : CEffAlgD16 T} {Sg : SpecsD16 I} {Ax : CAxD16 T} {Γ : Ctx S}

/-- The rules of `R` other than the rules `frame`, of typing and of equality. -/
def CRuleD16.NoFrame (R : Bool → CRuleD16 → Prop) (b : Bool) (c : CRuleD16) : Prop :=
  R b c ∧ c ≠ .frameReg ∧ c ≠ .frameLab ∧ c ≠ .eqFrameReg ∧ c ≠ .eqFrameLab

/-- `J ∗ F`: the frame beside the stoup type and the type. -/
noncomputable def CJudgD16.star : (j : CJudgD16 T 𝓔) → CAssnD16 T j.ctx → CJudgD16 T 𝓔
  | .reg μ L r P ε, F => .reg μ (L.star F) r (P.star F) ε
  | .lab μ L t M, F => .lab μ (L.star F) t (M.star F)
  | .eqReg b L r r' P, F => .eqReg b (L.star F) r r' (P.star F)
  | .eqLab b L t t' M, F => .eqLab b (L.star F) t t' (M.star F)

/-- The judgements of `Ty` beside a frame. -/
inductive CJudgD16.FrameImage (Ty : CJudgD16 T 𝓔 → Prop) : CJudgD16 T 𝓔 → Prop
  | mk {j : CJudgD16 T 𝓔} (F : CAssnD16 T j.ctx) : Ty j → FrameImage Ty (j.star F)

/-- The laws are closed under frame: an instance of a law beside a frame is an instance of the law,
given the typings that the law has as premises beside frames. -/
def CLawD16.FrameClosed (𝓔 : CEffAlgD16 T) (Ax : CAxD16 T) : Prop :=
  ∀ {Ty : CJudgD16 T 𝓔 → Prop} {b : Bool} {Γ : Ctx S} {l : S.LTy} {L : LTyRD16 T.parts Γ l}
    {r r' : CTmD16 T Γ l .reg} {P : CAssnD16 T Γ} (F : CAssnD16 T Γ), CLawD16 𝓔 Ax Ty b L r r' P →
    CLawD16 𝓔 Ax (CJudgD16.FrameImage Ty) b (L.star F) r r' (P.star F)

/-- What (S5) says of a judgement: it is derivable beside every frame, with the rules `R`. -/
def CJudgD16.FrameOK (Sg : SpecsD16 I) (Ax : CAxD16 T) (R : Bool → CRuleD16 → Prop) : CJudgD16 T 𝓔 → Prop
  | .reg (Γ := Γ) μ L r P ε => ∀ F : CAssnD16 T Γ, CDerOnD16 Sg 𝓔 Ax R (.reg μ (L.star F) r (P.star F) ε)
  | .lab (Γ := Γ) μ L t M => ∀ F : CAssnD16 T Γ, CDerOnD16 Sg 𝓔 Ax R (.lab μ (L.star F) t (M.star F))
  | .eqReg (Γ := Γ) b L r r' P => ∀ F : CAssnD16 T Γ,
      CDerOnD16 Sg 𝓔 Ax R (.eqReg b (L.star F) r r' (P.star F))
  | .eqLab (Γ := Γ) b L t t' M => ∀ F : CAssnD16 T Γ,
      CDerOnD16 Sg 𝓔 Ax R (.eqLab b (L.star F) t t' (M.star F))

/-- What (S5) says of a judgement, in one form for the four. -/
theorem CJudgD16.FrameOK.apply {R : Bool → CRuleD16 → Prop} {j : CJudgD16 T 𝓔} (h : j.FrameOK Sg Ax R)
    (F : CAssnD16 T j.ctx) : CDerOnD16 Sg 𝓔 Ax R (j.star F) := by
  cases j <;> exact h F

end Ref

end SSA
