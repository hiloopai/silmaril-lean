module

public import Silmaril.Logic.Milawa.Level10.Typed.Defs
public import Silmaril.Logic.Milawa.ClauseRewrite.Ordered.Thms
import Silmaril.Proofs.Logic.Milawa.Level10.Typed

public section

namespace Silmaril.Milawa.Level10.Typed

open OrderedRewrite (Batch)
open Level1 (Appeal)

theorem buildRecord_of_guard {ctx : Context} {fields : PlanFields} {steps : Batch}
    {children : List Appeal} (guard : recordGuard ctx fields steps children = true)
    (arity : Level8.TraceArities ctx) (facts : steps.rewriteFacts ctx)
    (checked : Appeal.checkForest ctx children = true) :
    ∃ witness, buildRecord ctx fields steps children = some witness ∧
      Level1.level.Accepts ctx witness steps.goal :=
  Proofs.buildRecord_of_guard guard arity facts checked

theorem buildRecord_of_contradiction_head {ctx : Context} {fields : PlanFields} {term : Term}
    {box : Level8.Hypbox} {trace : Level8.EqTrace.Tree} {rest : List Level8.CcStep}
    {children : List Appeal}
    (guard : recordGuard ctx fields ⟨⟨term, box, .contradiction trace⟩, rest⟩ children = true)
    (arity : Level8.TraceArities ctx) (facts : Level8.CcStepContradictionFacts ctx box trace)
    (tailFacts : ∀ step ∈ rest, step.rewriteFacts ctx)
    (checked : Appeal.checkForest ctx children = true) :
    let steps : Batch := ⟨⟨term, box, .contradiction trace⟩, rest⟩
    ∃ witness, buildRecord ctx fields steps children = some witness ∧
      Level1.level.Accepts ctx witness steps.goal :=
  Proofs.buildRecord_of_contradiction_head guard arity facts tailFacts checked

theorem ordered_of_recordGuard {ctx : Context} {fields : PlanFields} {steps : Batch}
    {children : List Appeal} (guard : recordGuard ctx fields steps children = true) :
    children.map Appeal.claim = orderedPremises fields.prime fields.forced :=
  Proofs.ordered_of_recordGuard guard

theorem split_of_recordGuard {ctx : Context} {fields : PlanFields} {steps : Batch}
    {children : List Appeal} (guard : recordGuard ctx fields steps children = true) :
    let split := steps.premises.split children
    split.1.map Appeal.claim = Level8.clause fields.prime ∧
      split.2.map Appeal.claim = fields.forced :=
  Proofs.split_of_recordGuard guard

/-- Use ordered predecessor derivations at the claims-only boundary. -/
theorem checkedChildren_of_derives {ctx : Context} {claims : List Formula}
    (proved : ∀ f ∈ claims, Level1.Derives ctx f) :
    ∃ children : List Appeal, children.map Appeal.claim = claims ∧
      Appeal.checkForest ctx children = true :=
  Proofs.checkedChildren_of_derives proved

theorem buildRecord_from_claims {ctx : Context} {fields : PlanFields} {steps : Batch}
    {claims : List Formula} (guard : recordClaimsGuard ctx fields steps claims = true)
    (arity : Level8.TraceArities ctx) (facts : steps.rewriteFacts ctx)
    (proved : ∀ f ∈ claims, Level1.Derives ctx f) :
    ∃ (children : List Appeal) (witness : Appeal),
      children.map Appeal.claim = claims ∧ buildRecord ctx fields steps children = some witness ∧
      Level1.level.Accepts ctx witness steps.goal :=
  Proofs.buildRecord_from_claims guard arity facts proved

theorem build_of_guard {ctx : Context} {worlds : List World} {input : RuleAppeal}
    {steps : Batch} (recomputed : recomputedBatch ctx worlds input = some steps)
    (guard : linkedGuard ctx worlds input = true)
    (arity : Level8.TraceArities ctx) (facts : steps.rewriteFacts ctx)
    (checked : Appeal.checkForest ctx input.children = true) :
    ∃ witness, build ctx worlds input = some witness ∧
      Level1.level.Accepts ctx witness input.conclusion :=
  Proofs.build_of_guard recomputed guard arity facts checked

end Silmaril.Milawa.Level10.Typed
