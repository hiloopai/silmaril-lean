module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.MetaSubst.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.MetaTerm.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.Sound.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.MetaEff.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.MetaRules.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaSubst.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

noncomputable section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I}

variable {𝓔 : CEffAlg9BA T}

/-- The context of a judgement. -/
@[reducible] def CJudg9BA.ctx : CJudg9BA T 𝓔 → Ctx S
  | .reg (Γ := Γ) _ _ _ _ _ => Γ
  | .lab (Γ := Γ) _ _ _ _ => Γ
  | .eqReg (Γ := Γ) _ _ _ _ _ => Γ
  | .eqLab (Γ := Γ) _ _ _ _ _ => Γ

/-- A value as a logical term, after a substitution: the value after the substitution, as a
logical term (`Tm.lg_subst`, in the direction of the rules). -/
@[csubst] theorem Tm.subst_all_lg {Γ Δ : Ctx S} {ξ : Comp Γ} {ζ : Comp Δ} {A : S.Ty}
    (v : Tm S .pure ξ.ctx A) (σ : MSubst ξ ζ) : v.lg.subst σ.all = (v.subst σ.val).lg :=
  (Tm.lg_subst v σ).symm

/-- The marking of the context of a judgement. -/
@[reducible] def CJudg9BA.mark : (j : CJudg9BA T 𝓔) → Comp j.ctx
  | .reg (ξ := ξ) _ _ _ _ _ => ξ
  | .lab (ξ := ξ) _ _ _ _ => ξ
  | .eqReg (ξ := ξ) _ _ _ _ _ => ξ
  | .eqLab (ξ := ξ) _ _ _ _ _ => ξ

/-- `J[σ]`: the substitution in the stoup type, the terms, the type and the effect.  The terms
take the substitution of the marked contexts; the types and the effect, its logical terms. -/
noncomputable def CJudg9BA.subst : (j : CJudg9BA T 𝓔) → {Δ : Ctx S} → {ζ : Comp Δ} → MSubst j.mark ζ →
    CJudg9BA T 𝓔
  | .reg μ L r P ε, _, _, σ =>
      .reg μ (L.substS σ.all) (r.subst σ) (P.substS σ.all) (𝓔.subst σ.all ε)
  | .lab μ L t M, _, _, σ => .lab μ (L.substS σ.all) (t.subst σ) (M.substS σ.all)
  | .eqReg b L r r' P, _, _, σ =>
      .eqReg b (L.substS σ.all) (r.subst σ) (r'.subst σ) (P.substS σ.all)
  | .eqLab b L t t' M, _, _, σ =>
      .eqLab b (L.substS σ.all) (t.subst σ) (t'.subst σ) (M.substS σ.all)

/-- The instances by a substitution of the judgements in `Ty`. -/
inductive CJudg9BA.SubstImage (Ty : CJudg9BA T 𝓔 → Prop) : CJudg9BA T 𝓔 → Prop
  | mk {j : CJudg9BA T 𝓔} {Δ : Ctx S} {ζ : Comp Δ} (σ : MSubst j.mark ζ) :
      Ty j → SubstImage Ty (j.subst σ)

/-- The laws are closed under substitution: an instance of a law by a substitution is an
instance of the law, given the instances of the typings that the law has as premises. -/
def CLaw9BA.SubstClosed (𝓔 : CEffAlg9BA T) (Ax : CAx9BA T) : Prop :=
  ∀ {Ty : CJudg9BA T 𝓔 → Prop} {b : Bool} {Γ Δ : Ctx S} {ξ : Comp Γ} {ζ : Comp Δ} {l : S.LTy}
    {L : LTyRD16 T.parts Γ l} {r r' : CTm9BA T Γ ξ l .reg} {P : CAssnD16 T Γ} (σ : MSubst ξ ζ),
    CLaw9BA 𝓔 Ax Ty b L r r' P →
    CLaw9BA 𝓔 Ax (CJudg9BA.SubstImage Ty) b (L.substS σ.all) (r.subst σ) (r'.subst σ) (P.substS σ.all)

/-- What (S3) says of a judgement: every instance of it by a substitution is derivable, with the
rules `R`. -/
def CJudg9BA.SubstOK (Sg : SpecsD16 I) (Ax : CAx9BA T) (R : Bool → CRuleD16 → Prop) : CJudg9BA T 𝓔 → Prop
  | .reg (ξ := ξ) μ L r P ε => ∀ (Δ : Ctx S) (ζ : Comp Δ) (σ : MSubst ξ ζ),
      CDerOn9BA Sg 𝓔 Ax R
        (.reg μ (L.substS σ.all) (r.subst σ) (P.substS σ.all) (𝓔.subst σ.all ε))
  | .lab (ξ := ξ) μ L t M => ∀ (Δ : Ctx S) (ζ : Comp Δ) (σ : MSubst ξ ζ),
      CDerOn9BA Sg 𝓔 Ax R (.lab μ (L.substS σ.all) (t.subst σ) (M.substS σ.all))
  | .eqReg (ξ := ξ) b L r r' P => ∀ (Δ : Ctx S) (ζ : Comp Δ) (σ : MSubst ξ ζ),
      CDerOn9BA Sg 𝓔 Ax R
        (.eqReg b (L.substS σ.all) (r.subst σ) (r'.subst σ) (P.substS σ.all))
  | .eqLab (ξ := ξ) b L t t' M => ∀ (Δ : Ctx S) (ζ : Comp Δ) (σ : MSubst ξ ζ),
      CDerOn9BA Sg 𝓔 Ax R
        (.eqLab b (L.substS σ.all) (t.subst σ) (t'.subst σ) (M.substS σ.all))

/-- What (S3) says of a judgement, in one form for the four. -/
theorem CJudg9BA.SubstOK.apply {Sg : SpecsD16 I} {Ax : CAx9BA T} {R : Bool → CRuleD16 → Prop} {j : CJudg9BA T 𝓔}
    (h : j.SubstOK Sg Ax R) {Δ : Ctx S} {ζ : Comp Δ} (σ : MSubst j.mark ζ) :
    CDerOn9BA Sg 𝓔 Ax R (j.subst σ) := by
  cases j <;> exact h Δ ζ σ

end Ref

end SSA
