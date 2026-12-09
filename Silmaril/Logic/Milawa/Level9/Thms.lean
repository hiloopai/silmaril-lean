module

public import Silmaril.Logic.Milawa.Level9.Defs
public import Silmaril.Logic.Milawa.ClauseRewrite.Thms
import Silmaril.Proofs.Logic.Milawa.Level9

public section

namespace Silmaril.Milawa.Level9

open ClauseRewrite
open Level1 (Appeal)

theorem compile_rewrite {ctx : Context} {world : World} {theoryName : String}
    {original result : List Term} {residual goal : Formula} {proof : Appeal}
    (wf : original.all (termAtbl ctx) = true)
    (recomputed : rewrite world theoryName original = some result)
    (resultGoal : clause result = some residual) (root : clause original = some goal)
    (fact : substituteIntoNotPequal ∈ ctx.theorems)
    (premise : Level1.level.Accepts ctx proof residual) :
    ∃ witness, compile proof original result [] [] = some witness ∧
      Level1.level.Accepts ctx witness goal :=
  Proofs.compile_rewrite wf recomputed resultGoal root fact premise

theorem accepts_iff {ctx : Context} {worlds : List World} {input : RuleAppeal} {f : Formula} :
    (ruleLevel worlds).Accepts ctx input f ↔ f = input.conclusion ∧
      Appeal.checkForest ctx input.children = true ∧
      ∃ witness, input.candidate ctx worlds = some witness ∧ Level1.level.Accepts ctx witness f :=
  Proofs.accepts_iff

theorem sourceResidual_child {ctx : Context} {worlds : List World} {input : RuleAppeal}
    {child : Appeal} (source : input.sourceResidual ctx worlds = some child) :
    input.children = [child] ∧ clause input.result = some child.claim :=
  Proofs.sourceResidual_child source

/-- A source-positive rule with checked children and the explicit library
fact has a checked witness for the exact source conclusion. -/
theorem accepts_of_sourceGuard {ctx : Context} {worlds : List World} {input : RuleAppeal}
    (source : input.sourceGuard ctx worlds = true)
    (children : Appeal.checkForest ctx input.children = true)
    (fact : substituteIntoNotPequal ∈ ctx.theorems) :
    (ruleLevel worlds).Accepts ctx input input.conclusion :=
  Proofs.accepts_of_sourceGuard source children fact

def ruleLevel_refines (worlds : List World) : (ruleLevel worlds).Refines Level1.level :=
  Proofs.refines worlds

theorem ruleLevel_contract (worlds : List World) : (ruleLevel worlds).Contract :=
  (ruleLevel_refines worlds).contract Level1.level_contract

theorem source_guard_of_accepts {ctx : Context} {worlds : List World}
    {input : RuleAppeal} {f : Formula} (accepted : (ruleLevel worlds).Accepts ctx input f) :
    input.sourceGuard ctx worlds = true ∧ f = input.conclusion :=
  Proofs.source_guard_of_accepts accepted

end Silmaril.Milawa.Level9
