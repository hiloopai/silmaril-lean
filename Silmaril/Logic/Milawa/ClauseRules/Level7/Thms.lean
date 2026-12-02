module

public import Silmaril.Logic.Milawa.ClauseRules.Level7.Defs
import Silmaril.Logic.Milawa.Level1.Thms
import Silmaril.Proofs.Logic.Milawa.Level7.LiftProgress
import Silmaril.Proofs.Logic.Milawa.Level7.LiftDerives
import Silmaril.Proofs.Logic.Milawa.Level7.Split

public section

namespace Silmaril.Milawa.ClauseRules.Level7

theorem unlimited_pass_decreases (term : Term) (unfinished : lifted term = false) :
    unliftedRank (liftStep none term).1 < unliftedRank term :=
  Proofs.unlimitedDecrease term unfinished

theorem limited_pass_decreases (term : Term) (budget : Nat) (unfinished : lifted term = false)
    (positive : 0 < budget) : (liftStep (some budget) term).2.getD 0 < budget :=
  Proofs.limitedDecrease term budget unfinished positive

theorem liftUnlimited_lifted (term : Term) : lifted (liftUnlimited term) = true := by
  fun_induction liftUnlimited term
  · assumption
  · assumption

theorem liftTerm_derives {ctx : Context} (basis : FactorBasis ctx)
    (normal : Builders.NormalArities ctx) (budget : Option Nat) {term : Term}
    (wf : Builders.TermOK ctx term) : Level1.Derives ctx (.pequal term (liftTerm budget term)) :=
  Proofs.liftTermDerives basis normal budget term wf

theorem check_iff {ctx : Context} {method : String} {claim : Formula}
    {children : List Formula} {extras : Option Extras} :
    check ctx method claim children extras = true ↔
      method = "CLAUSE.SPLIT-BLDR" ∧ ∃ e, extras = some e ∧ TermsOK ctx e.clause ∧
        Builders.clauseFormula e.clause = some claim ∧
        frontierFormulas (residuals e) = some children := by
  cases extras <;> simp [check, splitGuard, TermsOK, List.all_eq_true, and_assoc]

/-- Same-context soundness of the local split guard, from the inherited Level 6
entries. The source Level 7 outer wrapper has its own obligation tests. -/
theorem check_derives {ctx : Context} (ready : Level6.SourceContext ctx) {method : String}
    {claim : Formula} {children : List Formula} {extras : Option Extras}
    (accepted : check ctx method claim children extras = true)
    (premises : ∀ f ∈ children, Level1.Derives ctx f) : Level1.Derives ctx claim :=
  Proofs.splitCheckDerives ready accepted premises

theorem check_witness {ctx : Context} (ready : Level6.SourceContext ctx) {method : String}
    {claim : Formula} {children : List Formula} {extras : Option Extras}
    (accepted : check ctx method claim children extras = true)
    (premises : ∀ f ∈ children, Level1.Derives ctx f) :
    ∃ witness, Level1.level.Accepts ctx witness claim :=
  Level1.derives_witness (check_derives ready accepted premises)

universe u

theorem step_derives {Prior : Type u} {prior : Level6.PriorStep Prior} (inherited : prior.Sound)
    {ctx : Context} (ready : Level6.SourceContext ctx) {method : Level1.Method}
    {claim : Formula} {children : List Formula} {extras : StepExtras Prior}
    (accepted : step prior ctx method claim children extras = true)
    (premises : ∀ f ∈ children, Level1.Derives ctx f) : Level1.Derives ctx claim :=
  Proofs.stepDerives inherited ready accepted premises

end Silmaril.Milawa.ClauseRules.Level7
