module

public import Silmaril.SSA.KrishnaswamiStageOps.Conc.MetaStoup.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.Conc.MetaFrame.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/MetaStoup.lean
   Revision aec6fb553e800aebde68380dab7b86ef6da49fba. See docs/ssa/ssa-v2/krishnaswami-run-order.md. -/

@[expose] public section

namespace SSA.RunOrder

open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Specified.Ref (OpSpecs)

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {T : ThrModel I 𝒩} {𝓔 : CEffAlg T} {Sg : OpSpecs T} {Ax : CAx T}
  {Γ : Ctx S}
      {ξ : Comp Γ}

/-- **What (S4) asks of the rules `R` of its conclusion.**  The structural rules of the block of
(S6); the rules of the partial mode beside those of the total mode; weakening and `frame`
admissible for typing; and, where `R` has a rule `eq-effect`, the rules of equality that derive
the equation between the two results. -/
structure StoupRules (Sg : OpSpecs T) (𝓔 : CEffAlg T) (Ax : CAx T) (R : Bool → CRuleD16 → Prop) :
    Prop where
  /-- the structural rules of the block -/
  gen : ∀ c, c.isGen = true → R false c
  /-- the rules of the partial mode -/
  part : CRuleD16.HasPart R
  /-- (S2): weakening, for the typing of a label term -/
  wk : ∀ {Γ : Ctx S} {ξ : Comp Γ} {μ : Mode} {l k : S.LTy} {L : LTyR T.parts Γ l}
      {t : CTm T Γ ξ l (.lab k)}
    {M : LTyR T.parts Γ k}, CDerOn Sg 𝓔 Ax R (.lab μ L t M) → ∀ A : S.Ty,
    CDerOn Sg 𝓔 Ax R (.lab μ (L.wk (A := A)) t.wk M.wk)
  /-- (S2): weakening by a ghost variable, for the typing of a label term -/
  wkG : ∀ {Γ : Ctx S} {ξ : Comp Γ} {μ : Mode} {l k : S.LTy} {L : LTyR T.parts Γ l}
    {t : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k}, CDerOn Sg 𝓔 Ax R (.lab μ L t M) →
    ∀ A : S.Ty, CDerOn Sg 𝓔 Ax R (.lab μ (L.wk (A := A)) t.wkG M.wk)
  /-- (S5): `frame`, for the typing of a label term -/
  frameLab : ∀ {Γ : Ctx S} {ξ : Comp Γ} {μ : Mode} {l k : S.LTy} {L : LTyR T.parts Γ l}
    {t : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k}, CDerOn Sg 𝓔 Ax R (.lab μ L t M) →
    ∀ F : CAssn T Γ, CDerOn Sg 𝓔 Ax R (.lab μ (L.star F) t (M.star F))
  /-- (S5): `frame`, for the typing of a region -/
  frameReg : ∀ {Γ : Ctx S} {ξ : Comp Γ} {μ : Mode} {l : S.LTy} {L : LTyR T.parts Γ l}
      {r : CTm T Γ ξ l .reg}
    {P : CAssn T Γ} {ε : 𝓔.E Γ}, CDerOn Sg 𝓔 Ax R (.reg μ L r P ε) →
    ∀ F : CAssn T Γ, CDerOn Sg 𝓔 Ax R (.reg μ (L.star F) r (P.star F) ε)
  /-- the rules of equality used at `eq-effect` -/
  eqEff : R false .eqEffectReg ∨ R false .eqEffectLab → ∀ c, c.isStoupEq = true → R false c

/-- What (S4) says of a typing judgement with the stoup `M`: a label term of the type `M ∗ F`, in a
mode below, typed with the rules `R`, can be put for the stoup, and the result has the type beside
`F`, with the rules `R`.  The induction asks nothing of an equation: at `eq-effect` the equation
between the two results is derived from the equation of the premise, by stoup-β and the congruence
of the stoup binding. -/
def CJudg.StoupOK (Sg : OpSpecs T) (Ax : CAx T) (R : Bool → CRuleD16 → Prop) : CJudg T 𝓔 → Prop
  | .reg (Γ := Γ) (ξ := ξ) (l := l) μ M r P ε => ∀ (μ' : Mode) (l₀ : S.LTy) (L : LTyR T.parts Γ l₀)
      (t : CTm T Γ ξ l₀ (.lab l)) (F : CAssn T Γ), Mode.Below μ' μ →
      CDerOn Sg 𝓔 Ax R (.lab μ' L t (M.star F)) →
      CDerOn Sg 𝓔 Ax R (.reg μ' L (r.ssubst t) (P.star F) ε)
  | .lab (Γ := Γ) (ξ := ξ) (l := l) μ M s K => ∀ (μ' : Mode) (l₀ : S.LTy) (L : LTyR T.parts Γ l₀)
      (t : CTm T Γ ξ l₀ (.lab l)) (F : CAssn T Γ), Mode.Below μ' μ →
      CDerOn Sg 𝓔 Ax R (.lab μ' L t (M.star F)) →
      CDerOn Sg 𝓔 Ax R (.lab μ' L (s.ssubst t) (K.star F))
  | .eqReg _ _ _ _ _ => True
  | .eqLab _ _ _ _ _ => True

end Ref

end SSA.RunOrder
