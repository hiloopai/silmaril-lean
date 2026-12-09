module

public import Silmaril.Logic.Milawa.Level10.Defs
public import Silmaril.Logic.Milawa.ClauseRewrite.Thms
public import Silmaril.Logic.Milawa.Level10.Premises.Thms
import Silmaril.Proofs.Logic.Milawa.Level10

public section

namespace Silmaril.Milawa.Level10

open ClauseRewrite
open Level1 (Appeal)

/-- The terminal goal at the first quoted T connects to the original clause
through the exact reverse-order prefix. -/
theorem truth_chain {ctx : Context} {world : World} {original : List Term}
    {box : Hypbox} {prior : List Step}
    (wf : original.all (termAtbl ctx) = true)
    (computed : scanToTruth world original [] [] = some (.truth box prior)) :
    RewindChain ctx (some (originalGoal trueTerm box)) (prior.map Step.toTransition)
      (clause original) :=
  Proofs.truth_chain wf computed

theorem rewrite_chain {ctx : Context} {world : World} {theoryName : String}
    {original prime : List Term} {steps : List Step}
    (wf : original.all (termAtbl ctx) = true)
    (recomputed : rewrite world theoryName original = some (prime, steps)) :
    RewindChain ctx (clause prime) (steps.map Step.toTransition) (clause original) :=
  Proofs.rewrite_chain wf recomputed

theorem compile_rewrite {ctx : Context} {world : World} {theoryName : String}
    {original prime : List Term} {steps : List Step} {residual goal : Formula} {proof : Appeal}
    (wf : original.all (termAtbl ctx) = true)
    (recomputed : rewrite world theoryName original = some (prime, steps))
    (primeGoal : clause prime = some residual) (root : clause original = some goal)
    (fact : substituteIntoNotPequal ∈ ctx.theorems)
    (premise : Level1.level.Accepts ctx proof residual) :
    ∃ witness, rewindSteps proof (steps.map Step.toTransition) = some witness ∧
      Level1.level.Accepts ctx witness goal :=
  Proofs.compile_rewrite wf recomputed primeGoal root fact premise

/-- The reconstructed plan fixes both child roles before proof generation. -/
theorem sourceSpecial_ordered {ctx : Context} {worlds : List World} {input : RuleAppeal}
    {computed : SpecialPlan} (source : input.sourceSpecial ctx worlds = some computed) :
    input.plan.fields.prime = computed.prime ∧
    input.plan.fields.forced = computed.premises.forced ∧
    input.children.map Appeal.claim = computed.premises.formulas :=
  Proofs.sourceSpecial_ordered source

theorem accepts_iff {ctx : Context} {worlds : List World} {input : RuleAppeal} {f : Formula} :
    (ruleLevel worlds).Accepts ctx input f ↔ f = input.conclusion ∧
      Appeal.checkForest ctx input.children = true ∧
      ∃ witness, input.candidate ctx worlds = some witness ∧ Level1.level.Accepts ctx witness f :=
  Proofs.accepts_iff

/-- An open source-positive rule with checked children and the explicit library
fact has a checked witness for the exact source conclusion. -/
theorem accepts_of_sourceOpenGuard {ctx : Context} {worlds : List World} {input : RuleAppeal}
    (source : input.sourceOpenGuard ctx worlds = true)
    (children : Appeal.checkForest ctx input.children = true)
    (fact : substituteIntoNotPequal ∈ ctx.theorems) :
    (ruleLevel worlds).Accepts ctx input input.conclusion :=
  Proofs.accepts_of_sourceOpenGuard source children fact

def ruleLevel_refines (worlds : List World) : (ruleLevel worlds).Refines Level1.level :=
  Proofs.refines worlds

theorem ruleLevel_contract (worlds : List World) : (ruleLevel worlds).Contract :=
  (ruleLevel_refines worlds).contract Level1.level_contract

theorem source_guard_of_accepts {ctx : Context} {worlds : List World}
    {input : RuleAppeal} {f : Formula} (accepted : (ruleLevel worlds).Accepts ctx input f) :
    input.sourceGuard ctx worlds = true ∧ f = input.conclusion :=
  Proofs.source_guard_of_accepts accepted

end Silmaril.Milawa.Level10
