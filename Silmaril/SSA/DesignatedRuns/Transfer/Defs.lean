module

public import Silmaril.SSA.DesignatedRuns.ReadOnly.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.SoundRuns.Thms

/-!
# Effect transfer in direct SC typing

Neel Krishnaswami's `ssa-v2`, `SC/Conc/Sound.lean` and `SoundRuns.lean`.
The typing cases below adapt his proof of `CDerOn.soundIn`. The separation
of effect transfer and the characterization are new. See the
[guide](../../../../docs/ssa/ssa-v2/designated-runs.md).
-/

@[expose] public section

namespace SSA.DesignatedRuns

open Nom SepAlg Designated.Ref Designated.SC
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Es : EffSem I}
  {Sg : Specs I.toInterpretation} {𝓔 : CEffAlg T} {Ax : CAx T}
  {R : Bool → Ref.CRuleD16 → Prop}

/-- The typing induction needs no induction hypothesis for equations. -/
def TyMeaning (𝒮 : Safety.Moded T Sg) (Es : EffSem I) : CJudg T 𝓔 → Prop
  | j@(.reg ..) => j.SafeIn 𝒮 ∧ j.Eff Es
  | j@(.lab ..) => j.SafeIn 𝒮 ∧ j.Eff Es
  | .eqReg .. | .eqLab .. => True

/-- Transfer of the semantic effect from right to left at applications of
the two typing-side equality rules. Only derivable premises are considered. -/
structure Transfer (Sg : Specs I.toInterpretation) (𝓔 : CEffAlg T) (Ax : CAx T)
    (R : Bool → Ref.CRuleD16 → Prop) (Es : EffSem I) : Prop where
  reg : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l}
    {r r' : CTm T Γ ξ l .reg} {P : CAssn T Γ} {ε₀ ε : 𝓔.E Γ} {μ : Mode},
    R false .eqEffectReg → CDerOn Sg 𝓔 Ax R (.reg μ L r P ε₀) →
    CDerOn Sg 𝓔 Ax R (.eqReg false L r r' P) → CDerOn Sg 𝓔 Ax R (.reg .part L r' P ε) →
    CEffReg Es L r' P (𝓔.fx ε) → CEffReg Es L r P (𝓔.fx ε)
  lab : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} {L : LTyR T.parts Γ l}
    {t t' : CTm T Γ ξ l (.lab k)} {M₀ M : LTyR T.parts Γ k} {μ : Mode},
    R false .eqEffectLab → CDerOn Sg 𝓔 Ax R (.lab μ L t M₀) → M₀.set Fx.none = M.set Fx.none →
    CDerOn Sg 𝓔 Ax R (.eqLab false L t t' M) → CDerOn Sg 𝓔 Ax R (.lab .part L t' M) →
    CEffLab Es L t' M → CEffLab Es L t M

end SSA.DesignatedRuns
