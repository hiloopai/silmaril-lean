module

public import Silmaril.SSA.KrishnaswamiRevised.Conc.MetaSubst.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.MetaAssn.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.MetaEff.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.MetaRules.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaSubst.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I}

variable {𝓔 : CEffAlgD16 T}

/-- The context of a judgement. -/
@[reducible] def CJudgD16.ctx : CJudgD16 T 𝓔 → Ctx S
  | .reg (Γ := Γ) _ _ _ _ _ => Γ
  | .lab (Γ := Γ) _ _ _ _ => Γ
  | .eqReg (Γ := Γ) _ _ _ _ _ => Γ
  | .eqLab (Γ := Γ) _ _ _ _ _ => Γ

/-- `J[σ]`: the substitution in the stoup type, the terms, the type and the effect. -/
noncomputable def CJudgD16.subst : (j : CJudgD16 T 𝓔) → {Δ : Ctx S} → Subst j.ctx Δ →
    CJudgD16 T 𝓔
  | .reg μ L r P ε, _, σ => .reg μ (L.substS σ) (r.subst σ) (P.substS σ) (𝓔.subst σ ε)
  | .lab μ L t M, _, σ => .lab μ (L.substS σ) (t.subst σ) (M.substS σ)
  | .eqReg b L r r' P, _, σ => .eqReg b (L.substS σ) (r.subst σ) (r'.subst σ) (P.substS σ)
  | .eqLab b L t t' M, _, σ => .eqLab b (L.substS σ) (t.subst σ) (t'.subst σ) (M.substS σ)

/-- The instances by a substitution of the judgements in `Ty`. -/
inductive CJudgD16.SubstImage (Ty : CJudgD16 T 𝓔 → Prop) : CJudgD16 T 𝓔 → Prop
  | mk {j : CJudgD16 T 𝓔} {Δ : Ctx S} (σ : Subst j.ctx Δ) : Ty j → SubstImage Ty (j.subst σ)

/-- The laws are closed under substitution: an instance of a law by a substitution is an
instance of the law, given the instances of the typings that the law has as premises. -/
def CLawD16.SubstClosed (𝓔 : CEffAlgD16 T) (Ax : CAxD16 T) : Prop :=
  ∀ {Ty : CJudgD16 T 𝓔 → Prop} {b : Bool} {Γ Δ : Ctx S} {l : S.LTy} {L : LTyRD16 T.parts Γ l}
    {r r' : CTmD16 T Γ l .reg} {P : CAssnD16 T Γ} (σ : Subst Γ Δ), CLawD16 𝓔 Ax Ty b L r r' P →
    CLawD16 𝓔 Ax (CJudgD16.SubstImage Ty) b (L.substS σ) (r.subst σ) (r'.subst σ) (P.substS σ)

/-- What (S3) says of a judgement: every instance of it by a substitution is derivable, with the
rules `R`. -/
def CJudgD16.SubstOK (Sg : SpecsD16 I) (Ax : CAxD16 T) (R : Bool → CRuleD16 → Prop) : CJudgD16 T 𝓔 → Prop
  | .reg (Γ := Γ) μ L r P ε => ∀ (Δ : Ctx S) (σ : Subst Γ Δ),
      CDerOnD16 Sg 𝓔 Ax R (.reg μ (L.substS σ) (r.subst σ) (P.substS σ) (𝓔.subst σ ε))
  | .lab (Γ := Γ) μ L t M => ∀ (Δ : Ctx S) (σ : Subst Γ Δ),
      CDerOnD16 Sg 𝓔 Ax R (.lab μ (L.substS σ) (t.subst σ) (M.substS σ))
  | .eqReg (Γ := Γ) b L r r' P => ∀ (Δ : Ctx S) (σ : Subst Γ Δ),
      CDerOnD16 Sg 𝓔 Ax R (.eqReg b (L.substS σ) (r.subst σ) (r'.subst σ) (P.substS σ))
  | .eqLab (Γ := Γ) b L t t' M => ∀ (Δ : Ctx S) (σ : Subst Γ Δ),
      CDerOnD16 Sg 𝓔 Ax R (.eqLab b (L.substS σ) (t.subst σ) (t'.subst σ) (M.substS σ))

/-- What (S3) says of a judgement, in one form for the four. -/
theorem CJudgD16.SubstOK.apply {Sg : SpecsD16 I} {Ax : CAxD16 T} {R : Bool → CRuleD16 → Prop} {j : CJudgD16 T 𝓔}
    (h : j.SubstOK Sg Ax R) {Δ : Ctx S} (σ : Subst j.ctx Δ) : CDerOnD16 Sg 𝓔 Ax R (j.subst σ) := by
  cases j <;> exact h Δ σ

/-- Substitution does not look at the effects of a label type. -/
theorem LTyRD16.substS_set {Γ Δ : Ctx S} (σ : Subst Γ Δ) (φ : Fx) : {l : S.LTy} →
    (L : LTyRD16 T.parts Γ l) → (L.set φ).substS σ = (L.substS σ).set φ
  | _, .arr _ _ _ => rfl
  | _, .prod L M => congrArg₂ LTyRD16.prod (substS_set σ φ L) (substS_set σ φ M)
  | _, .top => rfl

/-- Label types with the same assertions have instances with the same assertions. -/
theorem LTyRD16.substS_set_eq {Γ Δ : Ctx S} {l : S.LTy} {L L' : LTyRD16 T.parts Γ l} {φ : Fx}
    (h : L.set φ = L'.set φ) (σ : Subst Γ Δ) : (L.substS σ).set φ = (L'.substS σ).set φ := by
  rw [← LTyRD16.substS_set, ← LTyRD16.substS_set, h]

end Ref

end SSA
