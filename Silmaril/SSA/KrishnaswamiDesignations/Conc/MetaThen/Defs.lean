module

public import Silmaril.SSA.KrishnaswamiValidity.Conc.MetaThen.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.MetaStoup.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/MetaThen.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {Γ : Ctx S} {ξ : Comp Γ}

namespace LTyR

@[simp] theorem seq_prod {l m : S.LTy} (L : LTyR I Γ l) (M : LTyR I Γ m) (φ : Fx) :
    (LTyR.prod L M).seq φ = .prod (L.seq φ) (M.seq φ) := rfl

end LTyR

variable {T : ThrModel I 𝒩} {𝓔 : CEffAlg T} {Sg : Specs I} {Ax : CAx T}

/-- What (S13) says of a judgement: it is derivable with the rules `R`, and, for a typing, so is
the judgement with `δ` after its effects.  An equation has no effect of its own, and does not
depend on those of its label types (the rule `eff`). -/
def CJudg.ThenOK (Sg : Specs I) (Ax : CAx T) (R : Bool → CRuleD16 → Prop) : CJudg T 𝓔 → Prop
  | .reg (Γ := Γ) μ L r P ε => CDerOn Sg 𝓔 Ax R (.reg μ L r P ε) ∧
      ∀ δ : 𝓔.E Γ, CDerOn Sg 𝓔 Ax R (.reg μ (L.seq (𝓔.fx δ)) r P (𝓔.seq ε δ))
  | .lab (Γ := Γ) μ L t M => CDerOn Sg 𝓔 Ax R (.lab μ L t M) ∧
      ∀ δ : 𝓔.E Γ, CDerOn Sg 𝓔 Ax R (.lab μ (L.seq (𝓔.fx δ)) t (M.seq (𝓔.fx δ)))
  | .eqReg b L r r' P => CDerOn Sg 𝓔 Ax R (.eqReg b L r r' P)
  | .eqLab b L t t' M => CDerOn Sg 𝓔 Ax R (.eqLab b L t t' M)

end Ref

end SSA.Designated
