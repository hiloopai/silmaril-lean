module

public import Silmaril.SSA.Krishnaswami.Conc.MetaAssn.Thms
public import Silmaril.SSA.Krishnaswami.Conc.MetaEff.Thms
public import Silmaril.SSA.Krishnaswami.Conc.MetaRules.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaSubst.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# (S3) Substitution of values (notes/concurrent/theorems.md 6.1, proofs-syntax.md)

A derivable judgement is derivable after a substitution of pure values for its value
variables.

It uses of the effect algebra that substitution goes through the formers and the generators,
(F1) "`≤` is closed under substitution" (`CEffAlg.le_subst`), and the last clause of (F5), "a
predicate does not depend on the arguments of the generators" (`CEffAlg.pred_subst`): the effect of
a label is its meaning, which no substitution changes, so the rules `⇒-intro`, `jump`, `then` and
`ro-inv` need `CEffAlg.fx_subst`.

* `CJudg.subst`: the substitution in a judgement.
* `CDerOn.substOK`: the induction, for the derivations with a set of rules that has `conseq`.  Each
  rule is kept; `conseq` is added after the rules with a fresh name.  `CDerOn.subst_reg`,
  `CDerOn.subst_lab`.
* `CDer.subst`: **(S3)**.  `CDer.subst_reg`, `CDer.subst_lab`: the two forms of the judgement.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I}

variable {𝓔 : CEffAlg T}

/-- The context of a judgement. -/
@[reducible] def CJudg.ctx : CJudg T 𝓔 → Ctx S
  | .reg (Γ := Γ) _ _ _ _ _ => Γ
  | .lab (Γ := Γ) _ _ _ _ => Γ
  | .eqReg (Γ := Γ) _ _ _ _ _ => Γ
  | .eqLab (Γ := Γ) _ _ _ _ _ => Γ

/-- `J[σ]`: the substitution in the stoup type, the terms, the type and the effect. -/
noncomputable def CJudg.subst : (j : CJudg T 𝓔) → {Δ : Ctx S} → Subst j.ctx Δ →
    CJudg T 𝓔
  | .reg μ L r P ε, _, σ => .reg μ (L.substS σ) (r.subst σ) (P.substS σ) (𝓔.subst σ ε)
  | .lab μ L t M, _, σ => .lab μ (L.substS σ) (t.subst σ) (M.substS σ)
  | .eqReg b L r r' P, _, σ => .eqReg b (L.substS σ) (r.subst σ) (r'.subst σ) (P.substS σ)
  | .eqLab b L t t' M, _, σ => .eqLab b (L.substS σ) (t.subst σ) (t'.subst σ) (M.substS σ)

/-- The instances by a substitution of the judgements in `Ty`. -/
inductive CJudg.SubstImage (Ty : CJudg T 𝓔 → Prop) : CJudg T 𝓔 → Prop
  | mk {j : CJudg T 𝓔} {Δ : Ctx S} (σ : Subst j.ctx Δ) : Ty j → SubstImage Ty (j.subst σ)

/-- The laws are closed under substitution: an instance of a law by a substitution is an
instance of the law, given the instances of the typings that the law has as premises. -/
def CLaw.SubstClosed (𝓔 : CEffAlg T) (Ax : CAx T) : Prop :=
  ∀ {Ty : CJudg T 𝓔 → Prop} {b : Bool} {Γ Δ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l}
    {r r' : CTm T Γ l .reg} {P : CAssn T Γ} (σ : Subst Γ Δ), CLaw 𝓔 Ax Ty b L r r' P →
    CLaw 𝓔 Ax (CJudg.SubstImage Ty) b (L.substS σ) (r.subst σ) (r'.subst σ) (P.substS σ)

/-- What (S3) says of a judgement: every instance of it by a substitution is derivable, with the
rules `R`. -/
def CJudg.SubstOK (Sg : Specs I) (Ax : CAx T) (R : CRule → Prop) : CJudg T 𝓔 → Prop
  | .reg (Γ := Γ) μ L r P ε => ∀ (Δ : Ctx S) (σ : Subst Γ Δ),
      CDerOn Sg 𝓔 Ax R (.reg μ (L.substS σ) (r.subst σ) (P.substS σ) (𝓔.subst σ ε))
  | .lab (Γ := Γ) μ L t M => ∀ (Δ : Ctx S) (σ : Subst Γ Δ),
      CDerOn Sg 𝓔 Ax R (.lab μ (L.substS σ) (t.subst σ) (M.substS σ))
  | .eqReg (Γ := Γ) b L r r' P => ∀ (Δ : Ctx S) (σ : Subst Γ Δ),
      CDerOn Sg 𝓔 Ax R (.eqReg b (L.substS σ) (r.subst σ) (r'.subst σ) (P.substS σ))
  | .eqLab (Γ := Γ) b L t t' M => ∀ (Δ : Ctx S) (σ : Subst Γ Δ),
      CDerOn Sg 𝓔 Ax R (.eqLab b (L.substS σ) (t.subst σ) (t'.subst σ) (M.substS σ))

/-- What (S3) says of a judgement, in one form for the four. -/
theorem CJudg.SubstOK.apply {Sg : Specs I} {Ax : CAx T} {R : CRule → Prop} {j : CJudg T 𝓔}
    (h : j.SubstOK Sg Ax R) {Δ : Ctx S} (σ : Subst j.ctx Δ) : CDerOn Sg 𝓔 Ax R (j.subst σ) := by
  cases j <;> exact h Δ σ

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

end SSA
