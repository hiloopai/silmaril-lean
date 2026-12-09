module

public import Silmaril.Logic.Milawa.Level9.Typed.Defs
public import Silmaril.Logic.Milawa.ClauseRewrite.Ordered.Thms
import Silmaril.Proofs.Logic.Milawa.Level9.Typed

public section

namespace Silmaril.Milawa.Level9.Typed

open ClauseRewrite
open Level1 (Appeal)

theorem slowTrace_witness {world : World} {term : Term} {trace : Level8.Trace} {ctx : Context}
    (computed : slowTrace world term = some trace)
    (guard : trace.guard ctx = true) (arity : Level8.TraceArities ctx)
    (facts : trace.contextFacts ctx) :
    ∃ proof, trace.compile ctx [] = some proof ∧ Level1.level.Accepts ctx proof trace.formula :=
  Proofs.slowTrace_witness computed guard arity facts

theorem reverseResidual_ok {ctx : Context} {forward : List Term}
    {proof : Appeal} {initial : Formula}
    (source : clause forward = some initial) (checked : Level1.level.Accepts ctx proof initial) :
    ∃ goal, clause forward.reverse = some goal ∧
      Level1.level.Accepts ctx (reverseResidual proof forward []) goal :=
  Proofs.reverseResidual_ok source checked

theorem build_of_guard {ctx : Context} {worlds : List World} {input : RuleAppeal}
    {plan : Prepared} (prepared : prepare ctx worlds input = some plan)
    (guard : linkedGuard ctx worlds input = true)
    (arity : Level8.TraceArities ctx) (facts : plan.steps.rewriteFacts ctx)
    (checked : Appeal.checkForest ctx input.children = true) :
    ∃ witness, build ctx worlds input = some witness ∧
      Level1.level.Accepts ctx witness input.conclusion :=
  Proofs.build_of_guard prepared guard arity facts checked

end Silmaril.Milawa.Level9.Typed
