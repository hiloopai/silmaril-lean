module

public import Silmaril.SSA.Krishnaswami.Conc.MetaRules.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.Eq.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaRules.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

/-!
# Derivations with a restricted set of rules

Neel Krishnaswami's `derive_rule_set` and `derive_rule_step` commands from
the earlier `Conc.MetaRules` read the constructors of `SSA.Ref.CDerRev`.
They generate `CRuleRev`, `CDerOnRev` and `CStepRev` in the same namespace.
The revised equality rules include `eqMeet`, `eqExLab`, `fixUnif` and `det`.
`CRuleRev.NoDet` excludes the last two along with both `eq-effect` rules.
-/

@[expose] public section

open Lean Meta Elab Command

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

derive_rule_set CDerRev as CRuleRev, CDerOnRev

deriving instance DecidableEq for CRuleRev

/-- The rules but `eq-effect`. -/
def CRuleRev.NoEqEffect (c : CRuleRev) : Prop := c ≠ .eqEffectReg ∧ c ≠ .eqEffectLab

instance instDecidablePredCRuleNoEqEffectRev : DecidablePred CRuleRev.NoEqEffect := fun c =>
  inferInstanceAs (Decidable (c ≠ .eqEffectReg ∧ c ≠ .eqEffectLab))

/-- The rules but `eq-effect` have no rule `eq-effect`. -/
theorem CRuleRev.NoEqEffect.not_or :
    ¬ (CRuleRev.NoEqEffect .eqEffectReg ∨ CRuleRev.NoEqEffect .eqEffectLab) :=
  fun h => h.elim (fun h => h.1 rfl) fun h => h.2 rfl

/-- The rules but `eq-effect`, `det` and `fix-unif`: the rules whose soundness asks nothing of an
equality of thread trees but its laws.  `det` is not known to be sound of the equality of pools
(`EqSem.DetSound`, `Conc/EqUnif.lean`), and `fix-unif` is here until uniformity (`EqSem.Unif`) is
proved of the equality of pools; both are sound of equality at a type. -/
def CRuleRev.NoDet (c : CRuleRev) : Prop := c.NoEqEffect ∧ c ≠ .det ∧ c ≠ .fixUnif

instance instDecidablePredCRuleNoDet : DecidablePred CRuleRev.NoDet := fun c =>
  inferInstanceAs (Decidable (c.NoEqEffect ∧ c ≠ .det ∧ c ≠ .fixUnif))

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {𝓔 : CEffAlgRev T} {Sg : Specs I} {Ax : CAx T}

/-- More rules derive more. -/
theorem CDerOnRev.mono {R R' : CRuleRev → Prop} (hR : ∀ c, R c → R' c) {j : CJudgRev T 𝓔}
    (h : CDerOnRev Sg 𝓔 Ax R j) : CDerOnRev Sg 𝓔 Ax R' j := by
  induction h <;> (rule_by_tag SSA.Ref.CDerOnRev <;> first | assumption | exact hR _ ‹_›)

/-- A judgement derivable with some of the rules is derivable. -/
theorem CDerOnRev.toCDer {R : CRuleRev → Prop} {j : CJudgRev T 𝓔} (h : CDerOnRev Sg 𝓔 Ax R j) :
    CDerRev Sg 𝓔 Ax j := by
  induction h <;> (rule_by_tag SSA.Ref.CDerRev <;> assumption)

/-- A derivable judgement is derivable with every rule. -/
theorem CDerRev.toOn {j : CJudgRev T 𝓔} (h : CDerRev Sg 𝓔 Ax j) : CDerOnRev Sg 𝓔 Ax (fun _ => True) j := by
  induction h <;> (rule_by_tag SSA.Ref.CDerOnRev <;> first | assumption | exact trivial)

/-- The rules of equality: those whose conclusion is an equation.  The two rules `eq-effect` are
rules of typing, with an equation as a premise. -/
def CRuleRev.isEq : CRuleRev → Bool
  | .reflReg | .symmReg | .transReg | .eqConseq | .eqNarrowReg | .eqOr | .eqEx | .eqBot
  | .eqFrameReg | .effReg | .reflLab | .symmLab | .transLab | .eqSubLab | .eqNarrowLab
  | .eqFrameLab | .effLab | .eqMeet | .eqExLab | .congFst | .congSnd | .congPair | .congLam
  | .congFix | .congSletLab
  | .congApp | .congLet | .congLetpair | .congOp | .congOpFresh | .congCase | .congSletReg
  | .andBeta1 | .andBeta2 | .andEta | .topEta | .arrEta | .stoupBetaLab | .arrBeta | .letBeta
  | .prodBeta | .prodEta | .sumBetaL | .sumBetaR | .sumEta | .stoupBetaReg | .zeroEta | .rewrite
  | .fixBeta | .fixNat | .fixDiag | .fixUnique | .fixUnif | .det | .congInhale | .congExhale | .congObserve
  | .congNew | .ghostAssnInhale | .ghostAssnExhale | .ghostAssnObserve | .congFork | .congJoin
  | .congDetach | .congNewlock | .congAcquire | .congRelease | .congDestroy | .law => true
  | _ => false

/-- The rules of `R` that are rules of typing. -/
def CRuleRev.Typing (R : CRuleRev → Prop) (c : CRuleRev) : Prop := R c ∧ c.isEq = false

/-- The judgement is a typing. -/
def CJudgRev.IsTy : CJudgRev T 𝓔 → Prop
  | .reg _ _ _ _ _ => True
  | .lab _ _ _ _ => True
  | .eqReg _ _ _ _ _ => False
  | .eqLab _ _ _ _ _ => False

derive_rule_step CDerRev as CRuleRev, CStepRev

end Ref

end SSA
