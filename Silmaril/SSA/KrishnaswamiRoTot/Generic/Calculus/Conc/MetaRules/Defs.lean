module

public import Silmaril.SSA.KrishnaswamiEqEffect.Generic.Calculus.Conc.MetaRules.Defs
public import Silmaril.SSA.KrishnaswamiRoTot.Generic.Calculus.Conc.Rules.Thms

/-!
**Neel Krishnaswami**, *ssa-v2*, `lean/SSA/Generic/Calculus/Conc/MetaRules.lean`
at `029ee33c7f2a022ced9aab709519aa7b191b8c63`. See `NOTICES/KrishnaswamiSSA`.

Reuse the flag-aware commands with the new enumeration. The description
of `NoDetRo` follows the hypotheses of the level theorem named at `8f0221eb387cd6d8c28889dfcb8d7a257952d98c`.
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

/-- Exclude the two transfers, `det` and unrestricted uniformity.
Name-preserving uniformity (`fixUnifN`) is still available. -/
def CRule.NoDet (c : CRule) : Prop := c.NoEqEffect ∧ c ≠ .det ∧ c ≠ .fixUnif

instance : DecidablePred CRule.NoDet := fun c =>
  inferInstanceAs (Decidable (c.NoEqEffect ∧ c ≠ .det ∧ c ≠ .fixUnif))

/-- Additionally exclude both read-only rules. In the author's
`CEq.sound_std_ofDet_lvl`, the rule set must exclude `roInvTot` at false
and supply the order laws if `det` or `fixUnif` is enabled. -/
def CRule.NoDetRo (c : CRule) : Prop := c.NoDet ∧ c ≠ .roInv ∧ c ≠ .roInvTot

instance : DecidablePred CRule.NoDetRo := fun c =>
  inferInstanceAs (Decidable (c.NoDet ∧ c ≠ .roInv ∧ c ≠ .roInvTot))

/-- Permit effect transfer only when its equation has flag `false`. -/
def CRule.EqEffFalse (b : Bool) (c : CRule) : Prop := b = false ∨ c.NoEqEffect

/-- `CRule.EqEffFalse` has no rule `eq-effect` at the flag `true`. -/
theorem CRule.EqEffFalse.noTrue :
    ¬ CRule.EqEffFalse true .eqEffectReg ∧ ¬ CRule.EqEffFalse true .eqEffectLab :=
  ⟨fun h => h.elim (fun h => Bool.noConfusion h) fun h => h.1 rfl,
    fun h => h.elim (fun h => Bool.noConfusion h) fun h => h.2 rfl⟩

/-- Exclude the two transfers and whole-lock acquire. -/
def CRule.NoEqEffectA1 (c : CRule) : Prop := c.NoEqEffect ∧ c ≠ .acquire1

instance : DecidablePred CRule.NoEqEffectA1 := fun c =>
  inferInstanceAs (Decidable (c.NoEqEffect ∧ c ≠ .acquire1))

/-- The rules but `eq-effect`, `det`, `fix-unif` and `acquire₁`. -/
def CRule.NoDetA1 (c : CRule) : Prop := c.NoEqEffectA1 ∧ c ≠ .det ∧ c ≠ .fixUnif

instance : DecidablePred CRule.NoDetA1 := fun c =>
  inferInstanceAs (Decidable (c.NoEqEffectA1 ∧ c ≠ .det ∧ c ≠ .fixUnif))

/-- Also exclude both read-only rules. Used by the derived rules in `AssnLaws`. -/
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

/-- Adjoin every equation rule at both flags. This does not add effect transfer. -/
def CRule.WithEq (R : Bool → CRule → Prop) (b : Bool) (c : CRule) : Prop := R b c ∨ c.isEq = true

/-- The rules of `R` that are rules of typing. -/
def CRule.Typing (R : Bool → CRule → Prop) (b : Bool) (c : CRule) : Prop :=
  R b c ∧ c.isEq = false

/-- The structural rules used in generation, excluding frame, then, both
read-only rules and both transfers. -/
def CRule.isGen : CRule → Bool
  | .forgetLab | .subLab | .narrowLab | .meet | .exLab | .conseq | .narrowReg | .or | .bot | .exReg
  | .forgetReg | .subEffectReg => true
  | _ => false

end SSA.V029ee33c.Ref
