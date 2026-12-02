module

import Silmaril.Logic.Milawa.Level8.Thms
import Silmaril.Logic.Milawa.Level8.EqTrace.Thms
import all Silmaril.Logic.Milawa.Level8.Inference.Defs
import all Silmaril.Logic.Milawa.Level8.TraceStep.Defs
import all Silmaril.Logic.Milawa.Level8.Witness.Defs

namespace Silmaril.Milawa.Level8

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

private def a : Term := .var "A"
private def b : Term := .var "B"
private def original : Term := .var "R"
private def zero : Term := .quote (.nat 0)

private def facts : Context where
  arities := [("EQUAL", 2), ("IFF", 2), ("IF", 3), ("NOT", 1)]
  axioms := [EqTrace.pequalReflexivity, EqTrace.notDefinition, EqTrace.equalWhenDiff]
  theorems := [EqTrace.notWhenNil, EqTrace.notTruthOrNotNil, EqTrace.pequalTransitivity,
    EqTrace.pequalCommutativity, EqTrace.iffTruthWhenNotNil, iffNilTruthContradiction,
    EqTrace.relationNilOrTruth false, EqTrace.relationNilOrTruth true, EqTrace.relationSymmetry true,
    EqTrace.iffFromEqual, EqTrace.relationTransitivity true,
    EqTrace.standardization .equalLeft, EqTrace.notUnequal, EqTrace.iffNotNil]

private def leaf (method : EqTrace.Method) (lhs rhs : Term) (mode : Bool) : EqTrace.Tree :=
  .node method ⟨lhs, rhs, mode⟩ []

private def nhyp (name : String) (lhs rhs : Term) : Term :=
  notTerm (binary name lhs rhs)

private def input (first : CcStep) (rest : List CcStep := [])
    (children : List Level1.Appeal := []) : RuleAppeal :=
  ⟨"RW.CCSTEP-LIST-BLDR", (rest.getLast?.getD first).originalGoal, children,
    .ccsteps (first :: rest)⟩

private def close (box : Hypbox) (trace : EqTrace.Tree) : CcStep :=
  ⟨original, box, .contradiction trace⟩

private def constantIff : CcStep :=
  close ⟨[], [notTerm nilTerm, b]⟩ (leaf .negativeIff nilTerm truthTerm true)

private def constantEqual : CcStep :=
  close ⟨[zero], []⟩ (leaf .secondary zero nilTerm false)

private def equalCtx : Context where
  arities := [("EQUAL", 2)]
  axioms := [EqTrace.equalWhenSame]
  theorems := [EqTrace.notTruthOrNotNil]

private def complementEqualRhs : Term := binary "EQUAL" nilTerm a
private def complementEqualHyp : Term := nhyp "EQUAL" a complementEqualRhs
private def complementEqual : CcStep :=
  close ⟨[b, complementEqualHyp], [a]⟩ (leaf .primary a complementEqualRhs false)

private def complementIffRhs : Term := ifTerm a nilTerm truthTerm
private def complementIffLeft : Term := nhyp "EQUAL" a b
private def complementIffRight : Term := nhyp "IFF" b complementIffRhs
private def complementIff : CcStep :=
  close ⟨[complementIffLeft], [complementIffRight]⟩
    (.node .trans1 ⟨a, complementIffRhs, true⟩
      [leaf .primary a b false, leaf .directIff b complementIffRhs true])

example : ruleLevel.check facts (input constantIff) =
    some (.por (literal original) (.por (literal (notTerm nilTerm)) (literal b))) := by decide

example : ruleLevel.check equalCtx (input constantEqual) =
    some (.por (literal original) (literal zero)) := by decide

example : ruleLevel.check facts (input complementEqual) =
    some (.por (.por (literal original) (.por (literal b) (literal complementEqualHyp)))
      (literal a)) := by decide

example : ruleLevel.check facts (input complementIff) =
    some (.por (.por (literal original) (literal complementIffLeft)) (literal complementIffRight)) :=
  by decide

private def liveCtx : Context :=
  { facts with axioms := Level6.Source.axiomGates, theorems := Level6.Source.theoremGates }

private theorem live : Level6.SourceContext liveCtx :=
  ⟨fun _ h => h, fun _ h => h, ⟨rfl, rfl, rfl, rfl⟩⟩

private theorem guardedClosure {box : Hypbox} {tree : EqTrace.Tree}
    (guard : (close box tree).guard liveCtx = true) :
    ∃ witness, contradictionWitness original box tree = some witness ∧
      Level1.level.Accepts liveCtx witness (close box tree).originalGoal :=
  ccstep_contradiction_witness guard (ccstep_contradiction_facts_of_guard live guard)

example : ∀ step ∈ [constantEqual, constantIff, complementEqual, complementIff],
    ∃ witness, Level1.level.Accepts liveCtx witness step.originalGoal := by
  intro step member
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · obtain ⟨witness, _, checked⟩ := guardedClosure
      (box := ⟨[zero], []⟩) (tree := leaf .secondary zero nilTerm false) (by decide)
    exact ⟨witness, checked⟩
  · obtain ⟨witness, _, checked⟩ := guardedClosure
      (box := ⟨[], [notTerm nilTerm, b]⟩) (tree := leaf .negativeIff nilTerm truthTerm true) (by decide)
    exact ⟨witness, checked⟩
  · obtain ⟨witness, _, checked⟩ := guardedClosure (box := ⟨[b, complementEqualHyp], [a]⟩)
      (tree := leaf .primary a complementEqualRhs false) (by decide)
    exact ⟨witness, checked⟩
  · obtain ⟨witness, _, checked⟩ := guardedClosure (box := ⟨[complementIffLeft], [complementIffRight]⟩)
      (tree := .node .trans1 ⟨a, complementIffRhs, true⟩
        [leaf .primary a b false, leaf .directIff b complementIffRhs true]) (by decide)
    exact ⟨witness, checked⟩

#print axioms ccstep_contradiction_facts_of_guard
#print axioms EqTrace.refute_relation_inputs

example : Level1.Derives facts complementIff.originalGoal :=
  ruleLevel_contract (by
    change ruleLevel.check facts (input complementIff) = some complementIff.originalGoal
    decide)

private def noComplementFact : Context :=
  { facts with theorems := facts.theorems.filter (· != EqTrace.notUnequal) }

example : (input complementEqual).sourceGuard noComplementFact = true := by decide
example : ((input complementEqual).lower noComplementFact).isNone = true := by decide

example : (close ⟨[complementIffLeft], []⟩ (leaf .primary a b false)).guard facts =
    false := by decide

example : (close ⟨[], []⟩ (leaf .negativeIff nilTerm truthTerm true)).guard facts =
    false := by decide

example : (input constantIff [] [.node .theorem constantIff.originalGoal [] .none]).sourceGuard
    facts = false := by decide

private def betaTail (box : Hypbox) (rhs : Term) : CcStep :=
  let term := Term.lambda ["X"] (.var "X") (.cons rhs .nil)
  ⟨term, box, .rewrite (.leaf ⟨box, term, rhs, true⟩ .beta)⟩

private def earlier : CcStep := betaTail constantIff.box original

private def listCtx : Context :=
  { facts with
    axioms := equalWhenSame :: facts.axioms
    theorems := [iffTWhenNotNil, iffTWhenNil, transitivityOfIff, iffFromPequal,
      relationReflexivity true, ifSpecialcaseSchema true true] ++ facts.theorems }

example : earlier.residualGoal = some constantIff.originalGoal := by decide

example : ruleLevel.check listCtx (input constantIff [earlier]) = some earlier.originalGoal :=
  by decide

example : (input earlier [constantIff]).sourceGuard listCtx = false := by decide

private def equalTail := betaTail ⟨[], [zero]⟩ original
private def complementaryEqualTail := betaTail ⟨[original, b, complementEqualHyp], []⟩ a
private def complementaryIffTail := betaTail ⟨[original, complementIffLeft], []⟩ complementIffRight

example : ruleLevel.check listCtx (input constantEqual [equalTail]) =
    some equalTail.originalGoal := by decide

example : ruleLevel.check listCtx (input complementEqual [complementaryEqualTail]) =
    some complementaryEqualTail.originalGoal := by decide

example : ruleLevel.check listCtx (input complementIff [complementaryIffTail]) =
    some complementaryIffTail.originalGoal := by decide

private def constIffTrace : EqTrace.Tree := leaf .negativeIff nilTerm truthTerm true

example : ∃ witness, compileCcsteps listCtx constantIff [earlier] [] = some witness ∧
    Level1.level.Accepts listCtx witness earlier.originalGoal := by
  have used : (ccstepRefutation constantIff.box constIffTrace).map
      (fun result => result.2.inputsOk listCtx) = some true := by decide
  have headFacts : CcStepContradictionFacts listCtx constantIff.box constIffTrace := by
    intro goal recipe built
    simpa only [built, Option.map_some, Option.some.injEq] using used
  have tailFacts : earlier.rewriteFacts listCtx := by
    refine ⟨?_, ⟨by decide, by decide, by decide, by decide⟩, ?_⟩
    · change iffFromPequal ∈ listCtx.theorems
      decide
    · intro impossible
      exact False.elim (by contradiction)
  exact compileCcsteps_of_contradiction_head (trace := constIffTrace) (by decide)
    ⟨by decide, by decide, by decide, by decide⟩ headFacts
    (fun step member => (List.mem_singleton.mp member).symm ▸ tailFacts) rfl

private def forceTrace (arg : Term) : Trace :=
  .leaf ⟨constantIff.box, arg, truthTerm, true⟩ .force

private def selectBranch (arg : Term) (body : Trace) : Trace :=
  .specialIf ⟨constantIff.box, ifTerm arg body.header.lhs nilTerm, body.header.rhs, true⟩
    (.truth nilTerm .truth) (forceTrace arg) body

private def forcedTail : CcStep :=
  let tail := selectBranch a (selectBranch b (.leaf ⟨constantIff.box, original, original, true⟩ .fail))
  ⟨tail.header.lhs, constantIff.box, .rewrite tail⟩

private def forcedGoals : List Formula := [(forceTrace a).formula, (forceTrace b).formula]
private def forcedChildren : List Level1.Appeal := forcedGoals.map (fun f => .node .theorem f [] .none)
private def forcedCtx : Context := { listCtx with theorems := forcedGoals ++ listCtx.theorems }

example : (ccstepPremises constantIff [forcedTail]).ordered = forcedGoals := by decide

example : ((ccstepPremises constantIff [forcedTail]).split forcedChildren).1.isNone = true := by decide

example : (((ccstepPremises constantIff [forcedTail]).split forcedChildren).2.map
    Level1.Appeal.claim) = forcedGoals := by decide

example : ruleLevel.check forcedCtx (ccstepsAppeal constantIff [forcedTail] forcedChildren) =
    some forcedTail.originalGoal := by decide

private def finalTail := betaTail constantIff.box forcedTail.term

example : ruleLevel.check forcedCtx (ccstepsAppeal constantIff [forcedTail, finalTail] forcedChildren) =
    some finalTail.originalGoal := by decide

example : (ccstepsAppeal constantIff [forcedTail] forcedChildren.reverse).sourceGuard forcedCtx =
    false := by decide

example : (ccstepsAppeal constantIff [forcedTail]
    (.node .theorem constantIff.originalGoal [] .none :: forcedChildren)).sourceGuard forcedCtx =
    false := by decide

#print axioms ccstep_contradiction_guard_iff
#print axioms ccstep_contradiction_witness
#print axioms ccstep_contradiction_lower
#print axioms compileCcsteps_of_contradiction_head
#print axioms ruleLevel_refines
#print axioms ruleLevel_contract

end Silmaril.Milawa.Level8
