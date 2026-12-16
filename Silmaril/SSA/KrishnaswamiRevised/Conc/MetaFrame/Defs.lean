module

public import Silmaril.SSA.Krishnaswami.Conc.MetaFrame.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.MetaStar.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.MetaRules.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaFrame.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {𝓔 : CEffAlgRev T} {Sg : Specs I} {Ax : CAx T} {Γ : Ctx S}

/-- The rules of `R` other than the rules `frame`, of typing and of equality. -/
def CRuleRev.NoFrame (R : CRuleRev → Prop) (c : CRuleRev) : Prop :=
  R c ∧ c ≠ .frameReg ∧ c ≠ .frameLab ∧ c ≠ .eqFrameReg ∧ c ≠ .eqFrameLab

/-- `J ∗ F`: the frame beside the stoup type and the type. -/
noncomputable def CJudgRev.star : (j : CJudgRev T 𝓔) → CAssn T j.ctx → CJudgRev T 𝓔
  | .reg μ L r P ε, F => .reg μ (L.star F) r (P.star F) ε
  | .lab μ L t M, F => .lab μ (L.star F) t (M.star F)
  | .eqReg b L r r' P, F => .eqReg b (L.star F) r r' (P.star F)
  | .eqLab b L t t' M, F => .eqLab b (L.star F) t t' (M.star F)

/-- The judgements of `Ty` beside a frame. -/
inductive CJudgRev.FrameImage (Ty : CJudgRev T 𝓔 → Prop) : CJudgRev T 𝓔 → Prop
  | mk {j : CJudgRev T 𝓔} (F : CAssn T j.ctx) : Ty j → FrameImage Ty (j.star F)

/-- The laws are closed under frame: an instance of a law beside a frame is an instance of the law,
given the typings that the law has as premises beside frames. -/
def CLawRev.FrameClosed (𝓔 : CEffAlgRev T) (Ax : CAx T) : Prop :=
  ∀ {Ty : CJudgRev T 𝓔 → Prop} {b : Bool} {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l}
    {r r' : CTm T Γ l .reg} {P : CAssn T Γ} (F : CAssn T Γ), CLawRev 𝓔 Ax Ty b L r r' P →
    CLawRev 𝓔 Ax (CJudgRev.FrameImage Ty) b (L.star F) r r' (P.star F)

/-- What (S5) says of a judgement: it is derivable beside every frame, with the rules `R`. -/
def CJudgRev.FrameOK (Sg : Specs I) (Ax : CAx T) (R : CRuleRev → Prop) : CJudgRev T 𝓔 → Prop
  | .reg (Γ := Γ) μ L r P ε => ∀ F : CAssn T Γ, CDerOnRev Sg 𝓔 Ax R (.reg μ (L.star F) r (P.star F) ε)
  | .lab (Γ := Γ) μ L t M => ∀ F : CAssn T Γ, CDerOnRev Sg 𝓔 Ax R (.lab μ (L.star F) t (M.star F))
  | .eqReg (Γ := Γ) b L r r' P => ∀ F : CAssn T Γ,
      CDerOnRev Sg 𝓔 Ax R (.eqReg b (L.star F) r r' (P.star F))
  | .eqLab (Γ := Γ) b L t t' M => ∀ F : CAssn T Γ,
      CDerOnRev Sg 𝓔 Ax R (.eqLab b (L.star F) t t' (M.star F))

/-- What (S5) says of a judgement, in one form for the four. -/
theorem CJudgRev.FrameOK.apply {R : CRuleRev → Prop} {j : CJudgRev T 𝓔} (h : j.FrameOK Sg Ax R)
    (F : CAssn T j.ctx) : CDerOnRev Sg 𝓔 Ax R (j.star F) := by
  cases j <;> exact h F

end Ref

end SSA
