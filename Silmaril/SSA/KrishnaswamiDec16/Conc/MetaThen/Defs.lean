module

public import Silmaril.SSA.KrishnaswamiRevised.Conc.MetaThen.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.MetaStoup.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaThen.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {Γ : Ctx S}

namespace LTyRD16

@[simp] theorem seq_prod {l m : S.LTy} (L : LTyRD16 I Γ l) (M : LTyRD16 I Γ m) (φ : Fx) :
    (LTyRD16.prod L M).seq φ = .prod (L.seq φ) (M.seq φ) := rfl

end LTyRD16

variable {T : ThrModelD16 I} {𝓔 : CEffAlgD16 T} {Sg : SpecsD16 I} {Ax : CAxD16 T}

/-- The rules of `R` other than the two rules `then`, with `sub-effect`; and, where `R` has a rule
`eq-effect`, with the two rules `eff` of equations.  What is added is added at the flag `false`:
`sub-effect` is a rule of typing, and the equation of `eq-effect` is at `false`.  So at the flag
`true` the rules are those of `R`. -/
def CRuleD16.NoThen (R : Bool → CRuleD16 → Prop) (b : Bool) (c : CRuleD16) : Prop :=
  (R b c ∧ c ≠ .thenReg ∧ c ≠ .thenLab) ∨ (b = false ∧ c = .subEffectReg) ∨
    ((R false .eqEffectReg ∨ R false .eqEffectLab) ∧ b = false ∧ (c = .effReg ∨ c = .effLab))

/-- What (S13) says of a judgement: it is derivable with the rules `R`, and, for a typing, so is
the judgement with `δ` after its effects.  An equation has no effect of its own, and does not
depend on those of its label types (the rule `eff`). -/
def CJudgD16.ThenOK (Sg : SpecsD16 I) (Ax : CAxD16 T) (R : Bool → CRuleD16 → Prop) : CJudgD16 T 𝓔 → Prop
  | .reg (Γ := Γ) μ L r P ε => CDerOnD16 Sg 𝓔 Ax R (.reg μ L r P ε) ∧
      ∀ δ : 𝓔.E Γ, CDerOnD16 Sg 𝓔 Ax R (.reg μ (L.seq (𝓔.fx δ)) r P (𝓔.seq ε δ))
  | .lab (Γ := Γ) μ L t M => CDerOnD16 Sg 𝓔 Ax R (.lab μ L t M) ∧
      ∀ δ : 𝓔.E Γ, CDerOnD16 Sg 𝓔 Ax R (.lab μ (L.seq (𝓔.fx δ)) t (M.seq (𝓔.fx δ)))
  | .eqReg b L r r' P => CDerOnD16 Sg 𝓔 Ax R (.eqReg b L r r' P)
  | .eqLab b L t t' M => CDerOnD16 Sg 𝓔 Ax R (.eqLab b L t t' M)

end Ref

end SSA
