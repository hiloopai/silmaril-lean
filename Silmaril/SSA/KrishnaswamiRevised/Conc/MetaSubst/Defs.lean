module

public import Silmaril.SSA.Krishnaswami.Conc.MetaSubst.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.MetaAssn.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.MetaEff.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.MetaRules.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaSubst.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I}

variable {𝓔 : CEffAlgRev T}

/-- The context of a judgement. -/
@[reducible] def CJudgRev.ctx : CJudgRev T 𝓔 → Ctx S
  | .reg (Γ := Γ) _ _ _ _ _ => Γ
  | .lab (Γ := Γ) _ _ _ _ => Γ
  | .eqReg (Γ := Γ) _ _ _ _ _ => Γ
  | .eqLab (Γ := Γ) _ _ _ _ _ => Γ

/-- `J[σ]`: the substitution in the stoup type, the terms, the type and the effect. -/
noncomputable def CJudgRev.subst : (j : CJudgRev T 𝓔) → {Δ : Ctx S} → Subst j.ctx Δ →
    CJudgRev T 𝓔
  | .reg μ L r P ε, _, σ => .reg μ (L.substS σ) (r.subst σ) (P.substS σ) (𝓔.subst σ ε)
  | .lab μ L t M, _, σ => .lab μ (L.substS σ) (t.subst σ) (M.substS σ)
  | .eqReg b L r r' P, _, σ => .eqReg b (L.substS σ) (r.subst σ) (r'.subst σ) (P.substS σ)
  | .eqLab b L t t' M, _, σ => .eqLab b (L.substS σ) (t.subst σ) (t'.subst σ) (M.substS σ)

/-- The instances by a substitution of the judgements in `Ty`. -/
inductive CJudgRev.SubstImage (Ty : CJudgRev T 𝓔 → Prop) : CJudgRev T 𝓔 → Prop
  | mk {j : CJudgRev T 𝓔} {Δ : Ctx S} (σ : Subst j.ctx Δ) : Ty j → SubstImage Ty (j.subst σ)

/-- The laws are closed under substitution: an instance of a law by a substitution is an
instance of the law, given the instances of the typings that the law has as premises. -/
def CLawRev.SubstClosed (𝓔 : CEffAlgRev T) (Ax : CAx T) : Prop :=
  ∀ {Ty : CJudgRev T 𝓔 → Prop} {b : Bool} {Γ Δ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l}
    {r r' : CTm T Γ l .reg} {P : CAssn T Γ} (σ : Subst Γ Δ), CLawRev 𝓔 Ax Ty b L r r' P →
    CLawRev 𝓔 Ax (CJudgRev.SubstImage Ty) b (L.substS σ) (r.subst σ) (r'.subst σ) (P.substS σ)

/-- What (S3) says of a judgement: every instance of it by a substitution is derivable, with the
rules `R`. -/
def CJudgRev.SubstOK (Sg : Specs I) (Ax : CAx T) (R : CRuleRev → Prop) : CJudgRev T 𝓔 → Prop
  | .reg (Γ := Γ) μ L r P ε => ∀ (Δ : Ctx S) (σ : Subst Γ Δ),
      CDerOnRev Sg 𝓔 Ax R (.reg μ (L.substS σ) (r.subst σ) (P.substS σ) (𝓔.subst σ ε))
  | .lab (Γ := Γ) μ L t M => ∀ (Δ : Ctx S) (σ : Subst Γ Δ),
      CDerOnRev Sg 𝓔 Ax R (.lab μ (L.substS σ) (t.subst σ) (M.substS σ))
  | .eqReg (Γ := Γ) b L r r' P => ∀ (Δ : Ctx S) (σ : Subst Γ Δ),
      CDerOnRev Sg 𝓔 Ax R (.eqReg b (L.substS σ) (r.subst σ) (r'.subst σ) (P.substS σ))
  | .eqLab (Γ := Γ) b L t t' M => ∀ (Δ : Ctx S) (σ : Subst Γ Δ),
      CDerOnRev Sg 𝓔 Ax R (.eqLab b (L.substS σ) (t.subst σ) (t'.subst σ) (M.substS σ))

/-- What (S3) says of a judgement, in one form for the four. -/
theorem CJudgRev.SubstOK.apply {Sg : Specs I} {Ax : CAx T} {R : CRuleRev → Prop} {j : CJudgRev T 𝓔}
    (h : j.SubstOK Sg Ax R) {Δ : Ctx S} (σ : Subst j.ctx Δ) : CDerOnRev Sg 𝓔 Ax R (j.subst σ) := by
  cases j <;> exact h Δ σ

end Ref

end SSA
