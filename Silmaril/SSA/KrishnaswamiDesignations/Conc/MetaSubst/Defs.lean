module

public import Silmaril.SSA.KrishnaswamiValidity.Conc.MetaSubst.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.MetaAssn.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.MetaEff.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.MetaRules.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/MetaSubst.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {T : ThrModel I 𝒩}

variable {𝓔 : CEffAlg T}

/-- The context of a judgement. -/
@[reducible] def CJudg.ctx : CJudg T 𝓔 → Ctx S
  | .reg (Γ := Γ) _ _ _ _ _ => Γ
  | .lab (Γ := Γ) _ _ _ _ => Γ
  | .eqReg (Γ := Γ) _ _ _ _ _ => Γ
  | .eqLab (Γ := Γ) _ _ _ _ _ => Γ

/-- The marking of the context of a judgement. -/
@[reducible] def CJudg.mark : (j : CJudg T 𝓔) → Comp j.ctx
  | .reg (ξ := ξ) _ _ _ _ _ => ξ
  | .lab (ξ := ξ) _ _ _ _ => ξ
  | .eqReg (ξ := ξ) _ _ _ _ _ => ξ
  | .eqLab (ξ := ξ) _ _ _ _ _ => ξ

/-- `J[σ]`: the substitution in the stoup type, the terms, the type and the effect.  The terms
take the substitution of the marked contexts; the types and the effect, its logical terms. -/
noncomputable def CJudg.subst : (j : CJudg T 𝓔) → {Δ : Ctx S} → {ζ : Comp Δ} → MSubst j.mark ζ →
    CJudg T 𝓔
  | .reg μ L r P ε, _, _, σ =>
      .reg μ (L.substS σ.all) (r.subst σ) (P.substS σ.all) (𝓔.subst σ.all ε)
  | .lab μ L t M, _, _, σ => .lab μ (L.substS σ.all) (t.subst σ) (M.substS σ.all)
  | .eqReg b L r r' P, _, _, σ =>
      .eqReg b (L.substS σ.all) (r.subst σ) (r'.subst σ) (P.substS σ.all)
  | .eqLab b L t t' M, _, _, σ =>
      .eqLab b (L.substS σ.all) (t.subst σ) (t'.subst σ) (M.substS σ.all)

/-- The instances by a substitution of the judgements in `Ty`. -/
inductive CJudg.SubstImage (Ty : CJudg T 𝓔 → Prop) : CJudg T 𝓔 → Prop
  | mk {j : CJudg T 𝓔} {Δ : Ctx S} {ζ : Comp Δ} (σ : MSubst j.mark ζ) :
      Ty j → SubstImage Ty (j.subst σ)

/-- The laws are closed under substitution: an instance of a law by a substitution is an
instance of the law, given the instances of the typings that the law has as premises. -/
def CLaw.SubstClosed (𝓔 : CEffAlg T) (Ax : CAx T) : Prop :=
  ∀ {Ty : CJudg T 𝓔 → Prop} {b : Bool} {Γ Δ : Ctx S} {ξ : Comp Γ} {ζ : Comp Δ} {l : S.LTy}
    {L : LTyR T.parts Γ l} {r r' : CTm T Γ ξ l .reg} {P : CAssn T Γ} (σ : MSubst ξ ζ),
    CLaw 𝓔 Ax Ty b L r r' P →
    CLaw 𝓔 Ax (CJudg.SubstImage Ty) b (L.substS σ.all) (r.subst σ) (r'.subst σ) (P.substS σ.all)

/-- What (S3) says of a judgement: every instance of it by a substitution is derivable, with the
rules `R`. -/
def CJudg.SubstOK (Sg : Specs I) (Ax : CAx T) (R : Bool → CRuleD16 → Prop) : CJudg T 𝓔 → Prop
  | .reg (ξ := ξ) μ L r P ε => ∀ (Δ : Ctx S) (ζ : Comp Δ) (σ : MSubst ξ ζ),
      CDerOn Sg 𝓔 Ax R
        (.reg μ (L.substS σ.all) (r.subst σ) (P.substS σ.all) (𝓔.subst σ.all ε))
  | .lab (ξ := ξ) μ L t M => ∀ (Δ : Ctx S) (ζ : Comp Δ) (σ : MSubst ξ ζ),
      CDerOn Sg 𝓔 Ax R (.lab μ (L.substS σ.all) (t.subst σ) (M.substS σ.all))
  | .eqReg (ξ := ξ) b L r r' P => ∀ (Δ : Ctx S) (ζ : Comp Δ) (σ : MSubst ξ ζ),
      CDerOn Sg 𝓔 Ax R
        (.eqReg b (L.substS σ.all) (r.subst σ) (r'.subst σ) (P.substS σ.all))
  | .eqLab (ξ := ξ) b L t t' M => ∀ (Δ : Ctx S) (ζ : Comp Δ) (σ : MSubst ξ ζ),
      CDerOn Sg 𝓔 Ax R
        (.eqLab b (L.substS σ.all) (t.subst σ) (t'.subst σ) (M.substS σ.all))

/-- What (S3) says of a judgement, in one form for the four. -/
theorem CJudg.SubstOK.apply {Sg : Specs I} {Ax : CAx T} {R : Bool → CRuleD16 → Prop} {j : CJudg T 𝓔}
    (h : j.SubstOK Sg Ax R) {Δ : Ctx S} {ζ : Comp Δ} (σ : MSubst j.mark ζ) :
    CDerOn Sg 𝓔 Ax R (j.subst σ) := by
  cases j <;> exact h Δ ζ σ

/-- Substitution does not look at the effects of a label type. -/
theorem LTyR.substS_set {Γ Δ : Ctx S} (σ : Subst Γ Δ) (φ : Fx) : {l : S.LTy} →
    (L : LTyR T.parts Γ l) → (L.set φ).substS σ = (L.substS σ).set φ
  | _, .arr _ _ _ => rfl
  | _, .prod L M => congrArg₂ LTyR.prod (substS_set σ φ L) (substS_set σ φ M)
  | _, .top => rfl

/-- Label types with the same assertions have instances with the same assertions. -/
theorem LTyR.substS_set_eq {Γ Δ : Ctx S} {l : S.LTy} {L L' : LTyR T.parts Γ l} {φ : Fx}
    (h : L.set φ = L'.set φ) (σ : Subst Γ Δ) : (L.substS σ).set φ = (L'.substS σ).set φ := by
  rw [← LTyR.substS_set, ← LTyR.substS_set, h]

end Ref

end SSA.Designated
