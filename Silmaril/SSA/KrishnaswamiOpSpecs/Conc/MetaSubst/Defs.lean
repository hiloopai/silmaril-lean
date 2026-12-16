module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.MetaSubst.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Conc.MetaAssn.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Conc.MetaRules.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/MetaSubst.lean
   Revision db2bf41d12833a510b8ee1587ae99ffde24d850b. See docs/ssa/ssa-v2/krishnaswami-op-specs.md. -/

@[expose] public section

namespace SSA.Specified

open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated _root_.SSA.Designated.Ref

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {T : ThrModel I 𝒩}

variable {𝓔 : CEffAlg T}

/-- What (S3) says of a judgement: every instance of it by a substitution is derivable, with the
rules `R`. -/
def CJudg.SubstOK (Sg : OpSpecs T) (Ax : CAx T) (R : Bool → CRuleD16 → Prop) : CJudg T 𝓔 → Prop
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
theorem CJudg.SubstOK.apply {Sg : OpSpecs T} {Ax : CAx T} {R : Bool → CRuleD16 → Prop} {j : CJudg T 𝓔}
    (h : CJudg.SubstOK Sg Ax R j) {Δ : Ctx S} {ζ : Comp Δ} (σ : MSubst j.mark ζ) :
    CDerOn Sg 𝓔 Ax R (j.subst σ) := by
  cases j <;> exact h Δ ζ σ

end Ref

end SSA.Specified
