module

public import Silmaril.Logic.Milawa.ClauseRewrite.Ordered.Defs
public import Silmaril.Logic.Milawa.Level8.Thms

public section

namespace Silmaril.Milawa.OrderedRewrite

open Level8
open Level1 (Appeal)

theorem Batch.guard_claims (steps : Batch) (ctx : Context) (children : List Appeal) :
    steps.guard ctx children = steps.claimGuard ctx (children.map Appeal.claim) := by
  simp [Batch.guard, Batch.claimGuard, Batch.goal, Batch.premises, ccstepsAppeal,
    RuleAppeal.sourceGuard, Payload.method, Bool.and_assoc]

theorem Batch.build_of_guard {steps : Batch} {ctx : Context} {children : List Appeal}
    (guard : steps.guard ctx children = true) (arity : TraceArities ctx)
    (facts : steps.rewriteFacts ctx) (checked : Appeal.checkForest ctx children = true) :
    ∃ proof, steps.build ctx children = some proof ∧ Level1.level.Accepts ctx proof steps.goal :=
  candidateCcsteps_of_guard guard arity facts checked

theorem buildContradiction_of_guard {ctx : Context} {term : Term} {box : Hypbox}
    {trace : EqTrace.Tree} {rest : List CcStep} {children : List Appeal}
    (guard : (Batch.mk ⟨term, box, .contradiction trace⟩ rest).guard ctx children = true)
    (arity : TraceArities ctx) (facts : CcStepContradictionFacts ctx box trace)
    (restFacts : ∀ step ∈ rest, step.rewriteFacts ctx)
    (checked : Appeal.checkForest ctx children = true) :
    let steps := Batch.mk ⟨term, box, .contradiction trace⟩ rest
    ∃ proof, steps.build ctx children = some proof ∧ Level1.level.Accepts ctx proof steps.goal :=
  candidateCcsteps_of_contradiction_head guard arity facts restFacts checked

end Silmaril.Milawa.OrderedRewrite
