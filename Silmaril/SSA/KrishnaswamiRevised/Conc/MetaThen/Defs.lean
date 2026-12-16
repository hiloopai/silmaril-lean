module

public import Silmaril.SSA.Krishnaswami.Conc.MetaThen.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.MetaStoup.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaThen.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S}

variable {T : ThrModel I} {𝓔 : CEffAlgRev T} {Sg : Specs I} {Ax : CAx T}

/-- The rules of `R` other than the two rules `then`, with `sub-effect`; and, where `R` has a rule
`eq-effect`, with the two rules `eff` of equations. -/
def CRuleRev.NoThen (R : CRuleRev → Prop) (c : CRuleRev) : Prop :=
  (R c ∧ c ≠ .thenReg ∧ c ≠ .thenLab) ∨ c = .subEffectReg ∨
    ((R .eqEffectReg ∨ R .eqEffectLab) ∧ (c = .effReg ∨ c = .effLab))

/-- What (S13) says of a judgement: it is derivable with the rules `R`, and, for a typing, so is
the judgement with `δ` after its effects.  An equation has no effect of its own, and does not
depend on those of its label types (the rule `eff`). -/
def CJudgRev.ThenOK (Sg : Specs I) (Ax : CAx T) (R : CRuleRev → Prop) : CJudgRev T 𝓔 → Prop
  | .reg (Γ := Γ) μ L r P ε => CDerOnRev Sg 𝓔 Ax R (.reg μ L r P ε) ∧
      ∀ δ : 𝓔.E Γ, CDerOnRev Sg 𝓔 Ax R (.reg μ (L.seq (𝓔.fx δ)) r P (𝓔.seq ε δ))
  | .lab (Γ := Γ) μ L t M => CDerOnRev Sg 𝓔 Ax R (.lab μ L t M) ∧
      ∀ δ : 𝓔.E Γ, CDerOnRev Sg 𝓔 Ax R (.lab μ (L.seq (𝓔.fx δ)) t (M.seq (𝓔.fx δ)))
  | .eqReg b L r r' P => CDerOnRev Sg 𝓔 Ax R (.eqReg b L r r' P)
  | .eqLab b L t t' M => CDerOnRev Sg 𝓔 Ax R (.eqLab b L t t' M)

end Ref

end SSA
