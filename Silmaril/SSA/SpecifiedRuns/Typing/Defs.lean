module

public import Silmaril.SSA.SpecifiedRuns.Lift.Thms

/-!
# Direct typing on SC runs for lifted specifications

New Silmaril results for Neel Krishnaswami's `ssa-v2` at `db2bf41d`.
Use his inner equality theorem and transport the designated segment proof.
-/

@[expose] public section

namespace SSA.SpecifiedRuns

open Nom SepAlg Designated.Ref Designated.SC
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Es : EffSem I}
  {Sg : Specs I.toInterpretation} {𝓔 : CEffAlg T} {Ax : CAx T}
  {R : Bool → Ref.CRuleD16 → Prop}

/-- Right-to-left effect transfer at enabled applications of the two inner
equality rules. `D` identifies the derivable premises in a given calculus. -/
structure Transfer (D : CJudg T 𝓔 → Prop)
    (R : Bool → Ref.CRuleD16 → Prop) (Es : EffSem I) : Prop where
  reg : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l}
    {r r' : CTm T Γ ξ l .reg} {P : CAssn T Γ} {ε₀ ε : 𝓔.E Γ} {μ : Mode},
    R false .eqEffectReg → D (.reg μ L r P ε₀) →
    D (.eqReg false L r r' P) → D (.reg .part L r' P ε) →
    CEffReg Es L r' P (𝓔.fx ε) → CEffReg Es L r P (𝓔.fx ε)
  lab : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} {L : LTyR T.parts Γ l}
    {t t' : CTm T Γ ξ l (.lab k)} {M₀ M : LTyR T.parts Γ k} {μ : Mode},
    R false .eqEffectLab → D (.lab μ L t M₀) → M₀.set Fx.none = M.set Fx.none →
    D (.eqLab false L t t' M) → D (.lab .part L t' M) →
    CEffLab Es L t' M → CEffLab Es L t M

end SSA.SpecifiedRuns
