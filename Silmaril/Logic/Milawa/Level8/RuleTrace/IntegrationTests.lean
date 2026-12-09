module

import Silmaril.Logic.Milawa.Level8.Thms
import Silmaril.Logic.Milawa.Level8.RuleTrace.Conditional.Thms
import all Silmaril.Logic.Milawa.Level8.Inference.Defs
import all Silmaril.Logic.Milawa.Level8.TraceStep.Defs
import all Silmaril.Logic.Milawa.Level8.Witness.Defs

namespace Silmaril.Milawa.Level8

open RuleTrace (Application hypothesisSchema truthCases)

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

private def x : Term := .var "X"
private def y : Term := .var "Y"
private def box : Hypbox := ⟨[.var "P"], [.var "Q"]⟩

private def app (hyps : List Hypothesis) : Application :=
  ⟨⟨box, binary "F" x y, truthTerm, true⟩,
    ⟨"EXAMPLE", "REWRITE", hyps, "EQUAL", binary "F" x y, truthTerm, [], []⟩,
    [("X", x), ("Y", y)]⟩

private def conditional := app ([x, y, x].map fun term => ⟨term, .strong, true, 5⟩)
private def unconditional := app []

private def force (term : Term) : Trace := .leaf ⟨box, term, truthTerm, true⟩ .force
private def childY : Trace :=
  .transitivity (force y).header (force y) (force truthTerm)

private def children : List Trace := [force x, childY, force x]
private def root : Trace := .conditionalRule conditional children
private def other : Trace := .unconditionalRule unconditional

private def ordered : List Formula := [truthTerm, y, x].map (fun t => (force t).formula)
private def proofOf (claim : Formula) : Level1.Appeal := .node .theorem claim [] .none

private def ctx : Context where
  arities := [("F", 2), ("EQUAL", 2), ("IFF", 2), ("NOT", 1), ("IF", 3)]
  axioms := [literal truthTerm]
  theorems := ordered ++ [conditional.rule.formula, unconditional.rule.formula,
    hypothesisSchema, truthCases false, RuleTrace.iffFromEqual, transitivityOfIff,
    iffTWhenNotNil, iffTWhenNil, Inference.notTOrNotNil]

private def input (trace : Trace) (goals : List Formula) : RuleAppeal :=
  ⟨"RW.COMPILE-TRACE", trace.formula, goals.map proofOf, .compileTrace trace⟩

example : root.forced = [x, truthTerm, y, x].map (fun t => (force t).formula) := rfl
example : keepLast root.forced = ordered := by decide
example : other.forced = [] := rfl

example : (Trace.compileList ctx (ordered.map proofOf) children).map
    (List.map Level1.Appeal.claim) = some (children.map Trace.formula) := by decide

example : ruleLevel.check ctx (input root ordered) = some root.formula := by decide
example : ruleLevel.check ctx (input other []) = some other.formula := by decide
example : (input root ordered.reverse).sourceGuard ctx = false := by decide
example : (input root root.forced).sourceGuard ctx = false := by decide
example : (input (.conditionalRule conditional children.tail) ordered).sourceGuard ctx = false := by decide

private def ruleStep : CcStep := ⟨root.header.lhs, box, .rewrite root⟩

example : (ccstepPremises ruleStep []).ordered = ordered := by decide
example : ruleLevel.check ctx (ccstepsAppeal ruleStep [] (ordered.map proofOf)) =
    some ruleStep.originalGoal := by decide

private theorem rootFacts : root.contextFacts ctx := by
  refine ⟨?_, ?_, trivial, ⟨?_, trivial, trivial⟩, trivial, trivial⟩
  · exact (conditional.outputGuard_iff ctx).mp (by decide)
  · exact ((conditionalRuleStep conditional children).outputGuard_iff ctx).mp (by decide) |>.2
  · change transitivityOfIff ∈ ctx.theorems
    simp [ctx]

example : ∃ proof, root.compile ctx (ordered.map proofOf) = some proof ∧
    (input root ordered).lower ctx = some proof ∧
    Level1.level.Accepts ctx proof root.formula :=
  compile_trace_lower (input := input root ordered) rfl (by decide)
    ⟨by decide, by decide, by decide, by decide⟩ rootFacts (by decide)

#print axioms Trace.conditionalRule_guard_iff
#print axioms Trace.conditionalRule_forced
#print axioms Trace.unconditionalRule_forced
#print axioms Trace.compile_accepted

end Silmaril.Milawa.Level8
