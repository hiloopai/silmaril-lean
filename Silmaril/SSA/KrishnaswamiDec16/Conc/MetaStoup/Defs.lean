module

public import Silmaril.SSA.KrishnaswamiRevised.Conc.MetaStoup.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.MetaFrame.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaStoup.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {𝓔 : CEffAlgD16 T} {Sg : SpecsD16 I} {Ax : CAxD16 T} {Γ : Ctx S}

/-- The rules that (S4) uses at a rule `eq-effect`, for the equation between the two results: the
two rules of the stoup binding, stoup-β, the congruence of the stoup binding, `trans`, `symm`,
`refl`, `eff` and `frame` for an equation. -/
def CRuleD16.isStoupEq : CRuleD16 → Bool
  | .sletReg | .sletLab | .stoupBetaReg | .stoupBetaLab | .congSletReg | .congSletLab | .transReg
  | .transLab | .symmReg | .symmLab | .reflLab | .effReg | .effLab | .eqFrameReg | .eqFrameLab =>
    true
  | _ => false

/-- Where the set has a rule of the total mode that has a rule of the partial mode beside it, for a
loop, `fork` or `join`, it has the rule of the partial mode. -/
def CRuleD16.HasPart (R : Bool → CRuleD16 → Prop) : Prop :=
  (R false .fixTotal → R false .fix) ∧ (R false .forkTotal → R false .fork) ∧
    (R false .joinTotal → R false .join)

/-- **What (S4) asks of the rules `R` of its conclusion.**  The structural rules of the block of
(S6); the rules of the partial mode beside those of the total mode; weakening and `frame`
admissible for typing; and, where `R` has a rule `eq-effect`, the rules of equality that derive
the equation between the two results. -/
structure StoupRules (Sg : SpecsD16 I) (𝓔 : CEffAlgD16 T) (Ax : CAxD16 T) (R : Bool → CRuleD16 → Prop) :
    Prop where
  /-- the structural rules of the block -/
  gen : ∀ c, c.isGen = true → R false c
  /-- the rules of the partial mode -/
  part : CRuleD16.HasPart R
  /-- (S2): weakening, for the typing of a label term -/
  wk : ∀ {Γ : Ctx S} {μ : Mode} {l k : S.LTy} {L : LTyRD16 T.parts Γ l} {t : CTmD16 T Γ l (.lab k)}
    {M : LTyRD16 T.parts Γ k}, CDerOnD16 Sg 𝓔 Ax R (.lab μ L t M) → ∀ A : S.Ty,
    CDerOnD16 Sg 𝓔 Ax R (.lab μ (L.wk (A := A)) t.wk M.wk)
  /-- (S5): `frame`, for the typing of a label term -/
  frameLab : ∀ {Γ : Ctx S} {μ : Mode} {l k : S.LTy} {L : LTyRD16 T.parts Γ l}
    {t : CTmD16 T Γ l (.lab k)} {M : LTyRD16 T.parts Γ k}, CDerOnD16 Sg 𝓔 Ax R (.lab μ L t M) →
    ∀ F : CAssnD16 T Γ, CDerOnD16 Sg 𝓔 Ax R (.lab μ (L.star F) t (M.star F))
  /-- (S5): `frame`, for the typing of a region -/
  frameReg : ∀ {Γ : Ctx S} {μ : Mode} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {r : CTmD16 T Γ l .reg}
    {P : CAssnD16 T Γ} {ε : 𝓔.E Γ}, CDerOnD16 Sg 𝓔 Ax R (.reg μ L r P ε) →
    ∀ F : CAssnD16 T Γ, CDerOnD16 Sg 𝓔 Ax R (.reg μ (L.star F) r (P.star F) ε)
  /-- the rules of equality used at `eq-effect` -/
  eqEff : R false .eqEffectReg ∨ R false .eqEffectLab → ∀ c, c.isStoupEq = true → R false c

/-- What (S4) says of a typing judgement with the stoup `M`: a label term of the type `M ∗ F`, in a
mode below, typed with the rules `R`, can be put for the stoup, and the result has the type beside
`F`, with the rules `R`.  The induction asks nothing of an equation: at `eq-effect` the equation
between the two results is derived from the equation of the premise, by stoup-β and the congruence
of the stoup binding. -/
def CJudgD16.StoupOK (Sg : SpecsD16 I) (Ax : CAxD16 T) (R : Bool → CRuleD16 → Prop) : CJudgD16 T 𝓔 → Prop
  | .reg (Γ := Γ) (l := l) μ M r P ε => ∀ (μ' : Mode) (l₀ : S.LTy) (L : LTyRD16 T.parts Γ l₀)
      (t : CTmD16 T Γ l₀ (.lab l)) (F : CAssnD16 T Γ), Mode.Below μ' μ →
      CDerOnD16 Sg 𝓔 Ax R (.lab μ' L t (M.star F)) →
      CDerOnD16 Sg 𝓔 Ax R (.reg μ' L (r.ssubst t) (P.star F) ε)
  | .lab (Γ := Γ) (l := l) μ M s K => ∀ (μ' : Mode) (l₀ : S.LTy) (L : LTyRD16 T.parts Γ l₀)
      (t : CTmD16 T Γ l₀ (.lab l)) (F : CAssnD16 T Γ), Mode.Below μ' μ →
      CDerOnD16 Sg 𝓔 Ax R (.lab μ' L t (M.star F)) →
      CDerOnD16 Sg 𝓔 Ax R (.lab μ' L (s.ssubst t) (K.star F))
  | .eqReg _ _ _ _ _ => True
  | .eqLab _ _ _ _ _ => True

end Ref

end SSA
