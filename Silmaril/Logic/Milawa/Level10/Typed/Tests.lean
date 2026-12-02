module

import Silmaril.Logic.Milawa.Level9.Typed.Thms
import Silmaril.Logic.Milawa.Level9.Thms
import Silmaril.Logic.Milawa.Level10.Typed.Thms

meta import Silmaril.Logic.Milawa.Level1.Defs
meta import Silmaril.Logic.Milawa.Level9.Typed.Defs
meta import Silmaril.Logic.Milawa.Level10.Typed.Defs

namespace Silmaril.Milawa.TypedRewriteTests

open Level8
open Level1 (Appeal)
open OrderedRewrite (Batch)

private def x : Term := .var "X"
private def y : Term := .var "Y"
private def z : Term := .var "Z"
private def v : Term := .var "V"
private def w : Term := .var "W"
private def u : Term := .var "U"

private def fail (box : Hypbox) (term : Term) : Trace :=
  .leaf ⟨box, term, term, true⟩ .fail

private def force (box : Hypbox) (term : Term) : Trace :=
  .leaf ⟨box, term, truthTerm, true⟩ .force

private def ifTrue (box : Hypbox) (test yes no : Term) : Trace :=
  .specialIf ⟨box, ifTerm test yes no, yes, true⟩ (.truth no .truth)
    (force box test) (fail box yes)

private def step (trace : Trace) : CcStep :=
  ⟨trace.header.lhs, trace.header.box, .rewrite trace⟩

private def axiomProof (formula : Formula) : Appeal := .node .axiom formula [] .none

private def context (premises : List Formula) : Context :=
  { arities := [("IF", 3), ("IFF", 2), ("EQUAL", 2), ("NOT", 1)]
    axioms := premises ++ [literal truthTerm, equalWhenSame, Congruence.equalWhenSame, Congruence.equalWhenDiff,
      Congruence.reflexivity]
    theorems := [iffTWhenNotNil, iffTWhenNil, transitivityOfIff, relationTransitivity true, Inference.notTOrNotNil,
      relationReflexivity true, relationReflexivity false, iffFromPequal,
      Congruence.iffFromEqual, Congruence.pequalSymmetry, Congruence.pequalTransitivity,
      ifSpecialcaseSchema true true] }

private theorem arities (premises : List Formula) : TraceArities (context premises) :=
  ⟨rfl, rfl, rfl, rfl⟩

private theorem substitutionFacts (premises : List Formula) : LiteralSubstitutionFacts (context premises) :=
  ⟨by simp [context], by simp [context], by simp [context], by simp [context]⟩

private theorem openFacts {premises : List Formula} {trace : Trace}
    (traceFacts : trace.contextFacts (context premises)) (openRhs : obvious trace.header.rhs = false) :
    (step trace).rewriteFacts (context premises) := by
  refine ⟨traceFacts, substitutionFacts premises, ?_⟩
  intro proof
  simp [openRhs] at proof

private theorem ifFacts (premises : List Formula) (box : Hypbox) (test yes no : Term) :
    (ifTrue box test yes no).contextFacts (context premises) := by
  refine ⟨⟨by simp [context, IfBranch.truthy], fun _ => ⟨by simp [context], by simp [context]⟩⟩, trivial, by simp [fail, Trace.contextFacts, context]⟩

-- The open head's residual is the reverse done clause. Both FORCE formulas
-- carry a nonempty hypbox, and the previous step contributes the tail force.
private def firstTerm : Term := ifTerm x y z
private def secondTerm : Term := ifTerm v w u
private def openEarlier : Trace := ifTrue ⟨[secondTerm], []⟩ x y z
private def openHead : Trace := ifTrue ⟨[], [y]⟩ v w u
private def openSteps : Batch := ⟨step openHead, [step openEarlier]⟩
private def openResidual : Formula := .por (literal w) (literal y)
private def openHeadForce : Formula := (force ⟨[], [y]⟩ v).formula
private def openTailForce : Formula := (force ⟨[secondTerm], []⟩ x).formula
private def openForced : List Formula := [openHeadForce, openTailForce]
private def openFields : Level10.PlanFields := ⟨[firstTerm, secondTerm], [w, y], "DEFAULT", openForced⟩
private def openChildren : List Appeal := (openResidual :: openForced).map axiomProof
private def openCtx : Context := context (openResidual :: openForced)

example : openSteps.premises.residual = some openResidual := by decide
example : openSteps.premises.forced = openForced := by decide
example : Level10.Typed.recordGuard openCtx openFields openSteps openChildren = true := by decide
example : Level10.Typed.recordGuard openCtx openFields openSteps openChildren.reverse = false := by
  decide

private theorem openBatchFacts : openSteps.rewriteFacts openCtx := by
  intro current member
  change current ∈ [step openHead, step openEarlier] at member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact openFacts (ifFacts _ _ _ _ _) (by decide)
  · exact openFacts (ifFacts _ _ _ _ _) (by decide)

example : ∃ proof, Level10.Typed.buildRecord openCtx openFields openSteps openChildren = some proof ∧
    Level1.Derives openCtx openSteps.goal := by
  obtain ⟨proof, built, accepted⟩ := Level10.Typed.buildRecord_of_guard
    (ctx := openCtx) (fields := openFields) (steps := openSteps) (children := openChildren)
    (by decide) (arities _) openBatchFacts (by decide)
  exact ⟨proof, built, Level1.level_contract accepted⟩

private theorem openClaimsDerive :
    ∀ f ∈ openResidual :: openForced, Level1.Derives openCtx f := by
  intro f member
  simp only [openForced, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact Level1.level_contract (input := axiomProof openResidual) (by
      change Level1.level.check openCtx (axiomProof openResidual) = some openResidual
      decide)
  · exact Level1.level_contract (input := axiomProof openHeadForce) (by
      change Level1.level.check openCtx (axiomProof openHeadForce) = some openHeadForce
      decide)
  · exact Level1.level_contract (input := axiomProof openTailForce) (by
      change Level1.level.check openCtx (axiomProof openTailForce) = some openTailForce
      decide)

example : ∃ (children : List Appeal) (proof : Appeal),
    children.map Appeal.claim = openResidual :: openForced ∧
      Level10.Typed.buildRecord openCtx openFields openSteps children = some proof ∧
      Level1.level.Accepts openCtx proof openSteps.goal :=
  Level10.Typed.buildRecord_from_claims (by decide) (arities _) openBatchFacts openClaimsDerive

-- Close after an ordinary intervening step. The untouched suffix remains in
-- the closing hypbox, while only the processed prefix appears in the tail.
private def closedEarlier : Trace := ifTrue ⟨[v, w, u], []⟩ x y z
private def middle : Trace := fail ⟨[w, u], [y]⟩ v
private def closedHead : Trace := force ⟨[u], [v, y]⟩ w
private def closedSteps : Batch := ⟨step closedHead, [step middle, step closedEarlier]⟩
private def closedForced : List Formula := [closedHead.formula, (force ⟨[v, w, u], []⟩ x).formula]
private def closedFields : Level10.PlanFields := ⟨[firstTerm, v, w, u], [], "DEFAULT", closedForced⟩
private def closedChildren : List Appeal := closedForced.map axiomProof
private def closedCtx : Context := context closedForced

example : closedSteps.premises.residual = none := by decide
example : closedSteps.premises.forced = closedForced := by decide
example : Level10.Typed.recordGuard closedCtx closedFields closedSteps closedChildren = true := by
  decide
example : Level10.Typed.recordGuard closedCtx closedFields
    { closedSteps with rest := closedSteps.rest.reverse } closedChildren = false := by decide
example : Level10.Typed.recordGuard closedCtx { closedFields with prime := [w] }
    closedSteps closedChildren = false := by decide

private theorem closedBatchFacts : closedSteps.rewriteFacts closedCtx := by
  intro current member
  change current ∈ [step closedHead, step middle, step closedEarlier] at member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact ⟨trivial, substitutionFacts _, fun _ => ⟨.truth, rfl, by simp [QuotedFacts, closedCtx, context]⟩⟩
  · apply openFacts _ (by decide)
    simp [middle, fail, Trace.contextFacts, context]
  · exact openFacts (ifFacts _ _ _ _ _) (by decide)

example : ∃ proof,
    Level10.Typed.buildRecord closedCtx closedFields closedSteps closedChildren = some proof ∧
      Level1.Derives closedCtx closedSteps.goal := by
  obtain ⟨proof, built, accepted⟩ := Level10.Typed.buildRecord_of_guard
    (ctx := closedCtx) (fields := closedFields) (steps := closedSteps) (children := closedChildren)
    (by decide) (arities _) closedBatchFacts (by decide)
  exact ⟨proof, built, Level1.level_contract accepted⟩

private def identity (term : Term) : Term := .lambda ["A"] (.var "A") (.cons term .nil)
private def goal : Formula := .por (literal (identity x)) (literal y)
private def forward : Formula := .por (literal x) (literal y)
private def backward : Formula := .por (literal y) (literal x)
private def world : World := { index := 3, betamode := "ONCE", urwn := 1 }
private def shadow : World := { world with urwn := 0 }
private def ctx : Context := context [forward, backward]

private def level9 : Level9.RuleAppeal :=
  { conclusion := goal, children := [axiomProof forward], original := [identity x, y],
    result := [x, y], theoryName := "DEFAULT", worldIndex := 3 }

example : Level9.Typed.linkedGuard ctx [world] level9 = true := by decide
example : Level9.Typed.linkedGuard ctx [shadow, world] level9 = false := by decide
example : Level9.Typed.linkedGuard ctx [world] { level9 with children := [axiomProof backward] } =
    false := by decide
#guard (Level9.Typed.build ctx [world] level9).map Appeal.claim == some goal

private def level10 : Level10.RuleAppeal :=
  { conclusion := goal, children := [axiomProof backward], worldIndex := 3,
    plan := .fast ⟨[identity x, y], [y, x], "DEFAULT", []⟩ }

example : Level10.Typed.linkedGuard ctx [world] level10 = true := by decide
example : Level10.Typed.linkedGuard ctx [world] { level10 with children := [axiomProof forward] } =
    false := by decide
#guard (Level10.Typed.build ctx [world] level10).map Appeal.claim == some goal

private def localBeta (term : Term) (box : ClauseRewrite.Hypbox) : ClauseRewrite.Step :=
  let lhs := identity term
  let congr := ClauseRewrite.Trace.lambdaEquivByArgs box lhs lhs true (.fail box term term false)
  ⟨⟨lhs, term, box⟩, .transitivity box lhs term true congr (.betaReduction box lhs term true)⟩

private def localHead : ClauseRewrite.Step :=
  ⟨⟨y, y, ⟨[], [x]⟩⟩, .fail ⟨[], [x]⟩ y y true⟩

private def slow10 : Level10.RuleAppeal :=
  { level10 with plan := .slow level10.plan.fields [localHead, localBeta x ⟨[y], []⟩] }

example : Level10.Typed.linkedGuard ctx [world] slow10 = true := by decide
#guard (Level10.Typed.build ctx [world] slow10).map Appeal.claim == some goal

private def slow10Wrong : Level10.RuleAppeal :=
  { level10 with plan := .slow level10.plan.fields [localBeta x ⟨[y], []⟩, localHead] }

example : Level10.Typed.linkedGuard ctx [world] slow10Wrong = false := by decide

private def terminal : ClauseRewrite.Hypbox := ⟨[z], [x]⟩
private def closed10Fields : Level10.PlanFields := ⟨[identity x, truthTerm, z], [], "DEFAULT", []⟩
private def closed10Goal : Formula := .por (literal (identity x)) (.por (literal truthTerm) (literal z))
private def closed10 : Level10.RuleAppeal :=
  { level10 with conclusion := closed10Goal, children := []
                 plan := .slow closed10Fields
                   [Level10.truthRecord terminal, localBeta x ⟨[truthTerm, z], []⟩] }

example : Level10.Typed.linkedGuard ctx [world] closed10 = true := by decide
#guard (Level10.Typed.build ctx [world] closed10).map Appeal.claim == some closed10Goal

example :
    let parts := openSteps.premises.split openChildren
    parts.1.map Appeal.claim = some openResidual ∧ parts.2.map Appeal.claim = openForced :=
  Level10.Typed.split_of_recordGuard (ctx := openCtx) (fields := openFields)
    (steps := openSteps) (children := openChildren) (by decide)

example :
    let parts := closedSteps.premises.split closedChildren
    parts.1.map Appeal.claim = none ∧ parts.2.map Appeal.claim = closedForced :=
  Level10.Typed.split_of_recordGuard (ctx := closedCtx) (fields := closedFields)
    (steps := closedSteps) (children := closedChildren) (by decide)

#print axioms Level8.candidateCcsteps_of_guard
#print axioms Level8.candidateCcsteps_of_contradiction_head
#print axioms Level8.ccsteps_ordered_of_guard
#print axioms OrderedRewrite.Batch.guard_claims
#print axioms OrderedRewrite.Batch.build_of_guard
#print axioms OrderedRewrite.buildContradiction_of_guard
#print axioms Level9.sourceResidual_child
#print axioms Level9.Typed.reverseResidual_ok
#print axioms Level9.Typed.build_of_guard
#print axioms Level9.Typed.slowTrace_witness
#print axioms Level10.Typed.ordered_of_recordGuard
#print axioms Level10.Typed.split_of_recordGuard
#print axioms Level10.Typed.buildRecord_of_guard
#print axioms Level10.Typed.buildRecord_of_contradiction_head
#print axioms Level10.Typed.buildRecord_from_claims
#print axioms Level10.Typed.build_of_guard

end Silmaril.Milawa.TypedRewriteTests
