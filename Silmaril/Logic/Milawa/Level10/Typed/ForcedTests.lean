module

import Silmaril.Logic.Milawa.Level10.Typed.Thms

meta import Silmaril.Logic.Milawa.Level10.Typed.Defs

namespace Silmaril.Milawa.TypedForcedTests

open Level8
open Level1 (Appeal)
open Level10 (PlanFields)
open Level10.Typed
open OrderedRewrite (Batch)

private def x : Term := .var "X"
private def y : Term := .var "Y"
private def z : Term := .var "Z"
private def target : Term := binary "F" x y
private def rule (rhs : Term) : Rule :=
  ⟨"FORCE-EXAMPLE", "OUTSIDE", [⟨x, .strong, false, 0⟩, ⟨y, .weak, false, 0⟩,
    ⟨x, .weak, false, 0⟩], "IFF", target, rhs, [], []⟩

private def world (rhs : Term) : World :=
  { index := 5, forcingp := true,
    theories := [("SELECTED", .node "F" .empty .empty [("OUTSIDE", [rule rhs])])] }

private def forceFormula (box : Hypbox) (term : Term) : Formula :=
  (TraceHeader.mk box term truthTerm true).formula

private def forcedAt (box : Hypbox) : List Formula := [forceFormula box y, forceFormula box x]
private def sigma : Substitution := [("Y", y), ("X", x)]

private def ruleTrace (box : Hypbox) (rhs : Term) : Trace :=
  .conditionalRule ⟨⟨box, target, rhs, true⟩, rule rhs, sigma⟩
    ([x, y, x].map (ClauseRewrite.variableForce box))

private def step (trace : Trace) : CcStep := ⟨trace.header.lhs, trace.header.box, .rewrite trace⟩
private def unchanged (box : Hypbox) (term : Term) : CcStep :=
  step (.leaf ⟨box, term, term, true⟩ .fail)

private def ruleRecord (box : ClauseRewrite.Hypbox) (rhs : Term) : ClauseRewrite.Step :=
  ⟨⟨target, rhs, box⟩, .forcedVariableRule box target rhs (rule rhs) sigma [x, y, x]⟩

private def unchangedRecord (box : ClauseRewrite.Hypbox) (term : Term) : ClauseRewrite.Step :=
  ⟨⟨term, term, box⟩, .fail box term term true⟩

private def ctx (rhs : Term) (premises : List Formula) : Context :=
  { arities := [("F", 2), ("IFF", 2), ("EQUAL", 2), ("NOT", 1), ("IF", 3)]
    axioms := literal truthTerm :: premises
    theorems := [RuleTrace.truthCases true, RuleTrace.hypothesisSchema, (rule rhs).formula,
      relationReflexivity true, relationTransitivity true, iffTWhenNotNil, iffTWhenNil,
      transitivityOfIff, Inference.notTOrNotNil] }

private def axiomProof (formula : Formula) : Appeal := .node .axiom formula [] .none

private theorem arities (rhs : Term) (premises : List Formula) : TraceArities (ctx rhs premises) :=
  ⟨rfl, rfl, rfl, rfl⟩

private theorem substitutionFacts (rhs : Term) (premises : List Formula) :
    LiteralSubstitutionFacts (ctx rhs premises) :=
  ⟨by simp [ctx], by simp [ctx], by simp [ctx], by simp [ctx]⟩

private theorem forceFacts (box : Hypbox) (rhs : Term) (premises : List Formula) :
    (ruleTrace box rhs).contextFacts (ctx rhs premises) := by
  refine ⟨⟨by simp [ctx, rule, RuleTrace.Application.ruleMode], ?_⟩, ?_, ?_⟩
  · intro needs
    simp [RuleTrace.Application.needsIff, RuleTrace.Application.ruleMode, rule] at needs
  · intro _
    exact ⟨rfl, rfl, by simp [ctx]⟩
  · simp [ClauseRewrite.variableForce, Trace.contextFactsList, Trace.contextFacts, ctx]

private theorem nonObvious {term : Term} {context : Context} (h : obvious term = false) :
    obvious term = true → ObviousFacts context term := by simp [h]

-- Two live uses of the same rule accumulate distinct hypboxes, separated by
-- an ordinary step. Each use forces x, y, x in hypothesis order.
private def earlyBox : Hypbox := ⟨[z, target], []⟩
private def middleBox : Hypbox := ⟨[target], [x]⟩
private def lateBox : Hypbox := ⟨[], [z, x]⟩
private def openSteps : Batch :=
  ⟨step (ruleTrace lateBox x), [unchanged middleBox z, step (ruleTrace earlyBox x)]⟩
private def openForced : List Formula := forcedAt lateBox ++ forcedAt earlyBox
private def openResidual : Formula := .por (literal x) (.por (literal z) (literal x))
private def openCtx : Context := ctx x (openResidual :: openForced)
private def openFields : PlanFields := ⟨[target, z, target], [x, z, x], "SELECTED", openForced⟩
private def openFast : Level10.RuleAppeal :=
  ⟨"RW.CREWRITE-CLAUSE-PLAN-COMPILER", openSteps.goal,
    (openResidual :: openForced).map axiomProof, 5, .fast openFields⟩
private def openRecord : List ClauseRewrite.Step :=
  [ruleRecord ⟨[], [z, x]⟩ x, unchangedRecord ⟨[target], [x]⟩ z,
    ruleRecord ⟨[z, target], []⟩ x]
private def openSlow : Level10.RuleAppeal := { openFast with plan := .slow openFields openRecord }

example : recomputedBatch openCtx [world x] openSlow = some openSteps := rfl
example : openSteps.premises.ordered = openResidual :: openForced := by decide
example : linkedGuard openCtx [world x] openFast = true := by decide
example : linkedGuard openCtx [world x] openSlow = true := by decide
example : linkedGuard openCtx [world x]
    { openSlow with plan := .slow openFields openRecord.reverse } = false := by decide
example : linkedGuard openCtx [world x] { openFast with children := openFast.children.reverse } =
    false := by decide
example : linkedGuard openCtx [{ world x with theories := [] }, world x] openFast = false := by
  decide

private theorem openBatchFacts : openSteps.rewriteFacts openCtx := by
  intro current member
  change current ∈ [step (ruleTrace lateBox x), unchanged middleBox z,
    step (ruleTrace earlyBox x)] at member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact ⟨forceFacts _ _ _, substitutionFacts _ _, nonObvious rfl⟩
  · exact ⟨by simp [Trace.contextFacts, openCtx, ctx],
      substitutionFacts _ _, nonObvious rfl⟩
  · exact ⟨forceFacts _ _ _, substitutionFacts _ _, nonObvious rfl⟩

example : ∃ proof, build openCtx [world x] openSlow = some proof ∧
    Level1.level.Accepts openCtx proof openSlow.conclusion :=
  build_of_guard (steps := openSteps) rfl (by decide) (arities _ _) openBatchFacts (by decide)

-- A quoted-T result closes after the first processed variable. The target
-- in the unprocessed suffix remains only in the closing step's left box.
private def closedBox : Hypbox := ⟨[target], [z]⟩
private def closedSteps : Batch := ⟨step (ruleTrace closedBox truthTerm),
  [unchanged ⟨[target, target], []⟩ z]⟩
private def closedForced : List Formula := forcedAt closedBox
private def closedCtx : Context := ctx truthTerm closedForced
private def closedFields : PlanFields := ⟨[z, target, target], [], "SELECTED", closedForced⟩
private def closedFast : Level10.RuleAppeal :=
  ⟨"RW.CREWRITE-CLAUSE-PLAN-COMPILER", closedSteps.goal,
    closedForced.map axiomProof, 5, .fast closedFields⟩

private def closedSlow : Level10.RuleAppeal :=
  let record := [ruleRecord ⟨[target], [z]⟩ truthTerm, unchangedRecord ⟨[target, target], []⟩ z]
  { closedFast with plan := .slow closedFields record }

example : recomputedBatch closedCtx [world truthTerm] closedFast = some closedSteps := rfl
example : recomputedBatch closedCtx [world truthTerm] closedSlow = some closedSteps := rfl
example : closedSteps.premises.residual = none := by decide
example : closedSteps.premises.forced = closedForced := by decide
example : linkedGuard closedCtx [world truthTerm] closedFast = true := by decide

private theorem closedBatchFacts : closedSteps.rewriteFacts closedCtx := by
  intro current member
  change current ∈ [step (ruleTrace closedBox truthTerm), unchanged ⟨[target, target], []⟩ z]
    at member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact ⟨forceFacts _ _ _, substitutionFacts _ _,
      fun _ => ⟨.truth, rfl, by simp [closedCtx, QuotedFacts, ctx]⟩⟩
  · exact ⟨by simp [Trace.contextFacts, closedCtx, ctx],
      substitutionFacts _ _, nonObvious rfl⟩

example : ∃ proof, build closedCtx [world truthTerm] closedFast = some proof ∧
    Level1.level.Accepts closedCtx proof closedFast.conclusion :=
  build_of_guard (steps := closedSteps) rfl (by decide) (arities _ _) closedBatchFacts (by decide)

-- A later literal can close the clause while its earlier rule's forced
-- children still have to be supplied. No residual precedes them.
private def prefixForced : List Formula := forcedAt ⟨[truthTerm, z], []⟩
private def prefixFields : PlanFields := ⟨[target, truthTerm, z], [], "SELECTED", prefixForced⟩
private def prefixSteps : Batch := ⟨unchanged ⟨[z], [x]⟩ truthTerm,
  [step (ruleTrace ⟨[truthTerm, z], []⟩ x)]⟩
private def prefixCtx : Context := ctx x prefixForced
private def prefixFast : Level10.RuleAppeal :=
  { openFast with conclusion := prefixSteps.goal, children := prefixForced.map axiomProof,
                  plan := .fast prefixFields }

example : recomputedBatch prefixCtx [world x] prefixFast = some prefixSteps := rfl
example : prefixSteps.premises.ordered = prefixForced := by decide
example : linkedGuard prefixCtx [world x] prefixFast = true := by decide
example : linkedGuard prefixCtx [world x] { prefixFast with children := [] } = false := by decide
#guard (build prefixCtx [world x] prefixFast).map Appeal.claim == some prefixSteps.goal

#print axioms ClauseRewrite.variableForce_forced
#print axioms ClauseRewrite.variableForces_ordered
#print axioms Level10.Typed.build_of_guard

end Silmaril.Milawa.TypedForcedTests
