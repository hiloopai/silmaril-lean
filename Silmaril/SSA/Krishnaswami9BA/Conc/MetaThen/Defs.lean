module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.MetaThen.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.MetaStoup.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaThen.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {Γ : Ctx S} {ξ : Comp Γ}

variable {T : ThrModelD16 I} {𝓔 : CEffAlg9BA T} {Sg : SpecsD16 I} {Ax : CAx9BA T}

/-- What (S13) says of a judgement: it is derivable with the rules `R`, and, for a typing, so is
the judgement with `δ` after its effects.  An equation has no effect of its own, and does not
depend on those of its label types (the rule `eff`). -/
def CJudg9BA.ThenOK (Sg : SpecsD16 I) (Ax : CAx9BA T) (R : Bool → CRuleD16 → Prop) : CJudg9BA T 𝓔 → Prop
  | .reg (Γ := Γ) μ L r P ε => CDerOn9BA Sg 𝓔 Ax R (.reg μ L r P ε) ∧
      ∀ δ : 𝓔.E Γ, CDerOn9BA Sg 𝓔 Ax R (.reg μ (L.seq (𝓔.fx δ)) r P (𝓔.seq ε δ))
  | .lab (Γ := Γ) μ L t M => CDerOn9BA Sg 𝓔 Ax R (.lab μ L t M) ∧
      ∀ δ : 𝓔.E Γ, CDerOn9BA Sg 𝓔 Ax R (.lab μ (L.seq (𝓔.fx δ)) t (M.seq (𝓔.fx δ)))
  | .eqReg b L r r' P => CDerOn9BA Sg 𝓔 Ax R (.eqReg b L r r' P)
  | .eqLab b L t t' M => CDerOn9BA Sg 𝓔 Ax R (.eqLab b L t t' M)

end Ref

end SSA
