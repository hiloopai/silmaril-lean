module

public import Silmaril.Logic.Milawa.ClauseRules.Level7.Defs
public import Silmaril.Logic.Milawa.ClauseRules.Level7.Context.Thms
import Silmaril.Logic.Milawa.Level1.Thms
import Silmaril.Proofs.Logic.Milawa.Level7.Checker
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

theorem step_inherited {ctx : Context} {method : Level1.Method} {claim : Formula}
    {children : List Formula} {extras : Level6.Extras}
    (fallback : method ≠ .unsupported "CLAUSE.SPLIT-BLDR") :
    step ctx method claim children (.inherited extras) =
      Level6.step ctx method claim children extras := by
  unfold step
  split <;> simp_all

theorem step_derives {ctx : Context} (ready : Level6.SourceContext ctx) {method : Level1.Method}
    {claim : Formula} {children : List Formula} {extras : StepExtras}
    (accepted : step ctx method claim children extras = true)
    (premises : ∀ f ∈ children, Level1.Derives ctx f) : Level1.Derives ctx claim :=
  Proofs.stepDerives ready accepted premises

theorem proofp_iff {ctx : Context} {appeal : Appeal} :
    proofp ctx appeal = true ↔ SourceContext ctx ∧ checkTree ctx appeal = true :=
  Proofs.proofpIff

theorem accepts_iff {ctx : Context} {appeal : Appeal} {claim : Formula} :
    level.Accepts ctx appeal claim ↔
      SourceContext ctx ∧ checkTree ctx appeal = true ∧ appeal.claim = claim :=
  Proofs.acceptsIff

theorem check_tree_derives {ctx : Context} (ready : SourceContext ctx) {appeal : Appeal}
    (accepted : checkTree ctx appeal = true) : Level1.Derives ctx appeal.claim :=
  Proofs.checkTreeDerives ready appeal accepted

theorem check_forest_derives {ctx : Context} (ready : SourceContext ctx)
    {appeals : List Appeal} (accepted : checkForest ctx appeals = true) :
    ∀ f ∈ appeals.map Appeal.claim, Level1.Derives ctx f :=
  Proofs.checkForestDerives ready appeals accepted

theorem level_contract : level.Contract :=
  Proofs.levelContract

theorem checked_witness {ctx : Context} {appeal : Appeal} {claim : Formula}
    (accepted : level.Accepts ctx appeal claim) :
    ∃ witness, Level1.level.Accepts ctx witness claim :=
  Level1.derives_witness (level_contract accepted)

theorem check_sound {ctx : Context} {appeal : Appeal} {claim : Formula} {interpret : Interpretation}
    (accepted : level.Accepts ctx appeal claim) (compatible : Level1.Compatible interpret)
    (satisfies : ctx.Satisfies interpret) : claim.Valid interpret :=
  level_contract.sound accepted compatible satisfies

end Silmaril.Milawa.ClauseRules.Level7
