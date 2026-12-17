module

public import Silmaril.SSA.KrishnaswamiEqEffect.Generic.Calculus.Conc.MetaRules.Defs
public import Silmaril.SSA.KrishnaswamiRoTot.Generic.Calculus.Conc.Rules.Thms

/-!
**Neel Krishnaswami**, *ssa-v2*, `lean/SSA/Generic/Calculus/Conc/MetaRules.lean`
at `029ee33c7f2a022ced9aab709519aa7b191b8c63`. See `NOTICES/KrishnaswamiSSA`.

The command implementations are unchanged. Their generated enumeration
now includes the new total rule. The reference to the level theorem uses
the wording at `8f0221eb387cd6d8c28889dfcb8d7a257952d98c`.
-/

@[expose] public section

namespace SSA.V029ee33c.Ref

derive_rule_set CDer as CRule, CDerOn at SSA.Vff77e904.Ref.CJudg.flag with eqEffectReg eqEffectLab
derive_rule_step CDer as CRule, CStep at SSA.Vff77e904.Ref.CJudg.flag with eqEffectReg eqEffectLab

deriving instance DecidableEq for CRule

/-- The rules but `eq-effect`. -/
def CRule.NoEqEffect (c : CRule) : Prop := c ≠ .eqEffectReg ∧ c ≠ .eqEffectLab

instance : DecidablePred CRule.NoEqEffect := fun c =>
  inferInstanceAs (Decidable (c ≠ .eqEffectReg ∧ c ≠ .eqEffectLab))

/-- The rules but `eq-effect` have no rule `eq-effect`. -/
theorem CRule.NoEqEffect.not_or :
    ¬ (CRule.NoEqEffect .eqEffectReg ∨ CRule.NoEqEffect .eqEffectLab) :=
  fun h => h.elim (fun h => h.1 rfl) fun h => h.2 rfl

/-- The rules but `eq-effect`, `det` and `fix-unif`: the rules that are sound of the equality of
pools, given its laws.  `det` is not known to be sound of the equality of pools
(`EqSem.DetSound`, `SC/Conc/EqUnif.lean`), and `fix-unif` is here until uniformity (`EqSem.Unif`) is
proved of the equality of pools; both are sound of equality at a type.  The rule `fix-unif` for
names (`fixUnifN`) is among these rules: the equality of pools has what it asks
(`EqSem.pool_unifN`, `SC/Thread/PoolUnifEqR.lean`; in the order of four clauses
`EqSem.poolS_unifN`, `SC/Thread/PoolUnifEq.lean`). -/
def CRule.NoDet (c : CRule) : Prop := c.NoEqEffect ∧ c ≠ .det ∧ c ≠ .fixUnif

instance : DecidablePred CRule.NoDet := fun c =>
  inferInstanceAs (Decidable (c.NoEqEffect ∧ c ≠ .det ∧ c ≠ .fixUnif))

/-- The rules but `eq-effect`, `det`, `fix-unif` and `ro-inv`.  The one soundness on runs asks a
hypothesis for `det` and for `fix-unif`, and for no other rule (`CEq.sound_std_ofDet_lvl`,
`SC/Std/SoundRunsOrderLaws.lean`): a derivation with these rules has none.  (Before decision 74
it asked one for `ro-inv` in the total mode too.) -/
def CRule.NoDetRo (c : CRule) : Prop := c.NoDet ∧ c ≠ .roInv ∧ c ≠ .roInvTot

instance : DecidablePred CRule.NoDetRo := fun c =>
  inferInstanceAs (Decidable (c.NoDet ∧ c ≠ .roInv ∧ c ≠ .roInvTot))

/-- Every rule, with `eq-effect` at the flag `false` only: the rules of the calculus before
decision 72 (b), where the equation of `eq-effect` is at the flag `false`.  The theorems of the
reading before the switch that were about all the rules (`CDer`) are stated at this set. -/
def CRule.EqEffFalse (b : Bool) (c : CRule) : Prop := b = false ∨ c.NoEqEffect

/-- `CRule.EqEffFalse` has no rule `eq-effect` at the flag `true`. -/
theorem CRule.EqEffFalse.noTrue :
    ¬ CRule.EqEffFalse true .eqEffectReg ∧ ¬ CRule.EqEffFalse true .eqEffectLab :=
  ⟨fun h => h.elim (fun h => Bool.noConfusion h) fun h => h.1 rfl,
    fun h => h.elim (fun h => Bool.noConfusion h) fun h => h.2 rfl⟩

/-- The rules but `eq-effect` and `acquire₁`.  The theorems of the reading before the switch, at an
algebra that gives `⟨acquire₁(v)⟩` the predicate `nb`, are for a set of rules without `acquire₁`
(`CEffAlg.NoAcquire1`); the examples are derived with these rules. -/
def CRule.NoEqEffectA1 (c : CRule) : Prop := c.NoEqEffect ∧ c ≠ .acquire1

instance : DecidablePred CRule.NoEqEffectA1 := fun c =>
  inferInstanceAs (Decidable (c.NoEqEffect ∧ c ≠ .acquire1))

/-- The rules but `eq-effect`, `det`, `fix-unif` and `acquire₁`. -/
def CRule.NoDetA1 (c : CRule) : Prop := c.NoEqEffectA1 ∧ c ≠ .det ∧ c ≠ .fixUnif

instance : DecidablePred CRule.NoDetA1 := fun c =>
  inferInstanceAs (Decidable (c.NoEqEffectA1 ∧ c ≠ .det ∧ c ≠ .fixUnif))

/-- The rules but `eq-effect`, `det`, `fix-unif`, `ro-inv` and `acquire₁`.  The derived rules of
`Generic/Calculus/Conc/AssnLaws.lean` are for a set of rules that has these. -/
def CRule.NoDetRoA1 (c : CRule) : Prop := c.NoDetA1 ∧ c ≠ .roInv ∧ c ≠ .roInvTot

instance : DecidablePred CRule.NoDetRoA1 := fun c =>
  inferInstanceAs (Decidable (c.NoDetA1 ∧ c ≠ .roInv ∧ c ≠ .roInvTot))

/-- **The set of rules has neither `ro-inv` nor `ro-inv↓`** (the rule of the total mode, decision
78).  Both are typing rules, so they are used at the flag `false`.  The readings that do not
validate the two rules, safety thread by thread (`_seg`, `_byThread`), and the metatheorems that
invert a derivation ((S4), (S6), (S7)), ask this of the set of rules; the level reading (`_lvl`)
validates `ro-inv` and asks `¬ R false .roInvTot` only. -/
def CRule.NoRo (R : Bool → CRule → Prop) : Prop := ¬ R false .roInv ∧ ¬ R false .roInvTot

/-- The rules of equality: those whose conclusion is an equation.  The two rules `eq-effect` are
rules of typing, with an equation as a premise. -/
def CRule.isEq : CRule → Bool
  | .reflReg | .symmReg | .transReg | .eqConseq | .eqNarrowReg | .eqOr | .eqEx | .eqBot
  | .eqFrameReg | .effReg | .reflLab | .symmLab | .transLab | .eqSubLab | .eqNarrowLab
  | .eqFrameLab | .effLab | .eqMeet | .eqExLab | .congFst | .congSnd | .congPair | .congLam
  | .congFix | .congSletLab
  | .congApp | .congLet | .congLetpair | .congOp | .congOpFresh | .congCase | .congSletReg
  | .andBeta1 | .andBeta2 | .andEta | .topEta | .arrEta | .stoupBetaLab | .arrBeta | .letBeta
  | .prodBeta | .prodEta | .sumBetaL | .sumBetaR | .sumEta | .stoupBetaReg | .zeroEta | .rewrite
  | .fixBeta | .fixNat | .fixDiag | .fixUnique | .fixUnif | .fixUnifN | .det | .congObserve
  | .ghostAssnObserve | .congFork | .congJoin
  | .congDetach | .congNewlock | .congAcquire | .congRelease | .congDestroy | .law => true
  | _ => false

/-- The rules of `R`, with every rule of equality at every flag.  The equations that follow a
typing (`CJudg.Follows`, `Generic/Calculus/Conc/MetaCong.lean`) are derived with them: a set
without `eq-effect` gives one without `eq-effect` (`CRule.WithEq.noTrue`). -/
def CRule.WithEq (R : Bool → CRule → Prop) (b : Bool) (c : CRule) : Prop := R b c ∨ c.isEq = true

/-- The rules of `R` that are rules of typing. -/
def CRule.Typing (R : Bool → CRule → Prop) (b : Bool) (c : CRule) : Prop :=
  R b c ∧ c.isEq = false

/-- The structural rules of the block of (S6): all but `frame`, `then`, `ro-inv` and `eq-effect`
(`CRule.isStr`, `Generic/Calculus/Conc/MetaGen.lean`). -/
def CRule.isGen : CRule → Bool
  | .forgetLab | .subLab | .narrowLab | .meet | .exLab | .conseq | .narrowReg | .or | .bot | .exReg
  | .forgetReg | .subEffectReg => true
  | _ => false

end SSA.V029ee33c.Ref
