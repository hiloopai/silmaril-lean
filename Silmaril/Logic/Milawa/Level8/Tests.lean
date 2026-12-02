module

import Silmaril.Logic.Milawa.Level8.Thms
import Silmaril.Logic.Milawa.Level8.TraceStep.Thms
import Silmaril.Logic.Milawa.Level8.Inference.Thms
import Silmaril.Logic.Milawa.RulePremises.Thms
import all Silmaril.Logic.Milawa.Level8.TraceStep.Defs
import all Silmaril.Logic.Milawa.Level8.Inference.Defs
import all Silmaril.Logic.Milawa.Level8.Witness.Defs

open Silmaril.Milawa
open Silmaril.Milawa.Level8
open Silmaril.Milawa.Level8.Inference (notTOrNotNil)

private def q : Term := .var "Q"
private def r : Term := .var "R"
private def s : Term := .var "S"

private def notNil : Term := .call "NOT" (.cons nilTerm .nil)
private def ifNil : Term := .call "IF" (.cons nilTerm (.cons nilTerm (.cons truthTerm .nil)))

private def ctx : Context :=
  { arities := [("NOT", 1), ("EQUAL", 2), ("IFF", 2), ("IF", 3)]
    axioms := [literal truthTerm, equalWhenSame, definitionOfNot, .pequal (.var "X") (.var "X")]
    theorems := [iffTWhenNotNil, iffTWhenNil, transitivityOfIff, notTOrNotNil, iffFromPequal,
      reflexivityOfIff, relationReflexivity false, transitivityOfPequal, pequalCommutativity,
      notCongruence, notWhenNil, notWhenNotNil, ifSpecialcaseSchema false false,
      ifSpecialcaseSchema false true, ifSpecialcaseSchema true false, ifSpecialcaseSchema true true,
      iffNilTruthContradiction] }

private def leaf (claim : Formula) : Level1.Appeal :=
  .node .theorem claim [] .none

private def proofInput (steps : List CcStep) (f : Formula) (premises : List Formula) : RuleAppeal :=
  ⟨"RW.CCSTEP-LIST-BLDR", f, premises.map leaf, .ccsteps steps⟩

private def withPremises (premises : List Formula) : Context :=
  { ctx with theorems := premises ++ ctx.theorems }

private def beta (rhs : Term) (box : Hypbox) (iffp : Bool := true) : Trace :=
  .leaf ⟨box, .lambda ["X"] (.var "X") (.cons rhs .nil), rhs, iffp⟩ .beta

private def betaStep (rhs : Term) (box : Hypbox) : CcStep :=
  let trace := beta rhs box
  ⟨trace.header.lhs, box, .rewrite trace⟩

private def ordinary (box : Hypbox) (residual : Formula) : Bool :=
  let step := betaStep q box
  ruleLevel.check (withPremises [residual]) (proofInput [step] step.originalGoal [residual])
    == some step.originalGoal

example : ordinary ⟨[], []⟩ (literal q) = true := by decide
example : ordinary ⟨[r], []⟩ (.por (literal r) (literal q)) = true := by decide
example : ordinary ⟨[], [s]⟩ (.por (literal q) (literal s)) = true := by decide
example : ordinary ⟨[r], [s]⟩ (.por (literal r) (.por (literal q) (literal s))) = true := by decide

private def closesByBeta (term : Term) (box : Hypbox) : Bool :=
  let step := betaStep term box
  ruleLevel.check ctx (proofInput [step] step.originalGoal []) == some step.originalGoal

example : closesByBeta truthTerm ⟨[], []⟩ = true := by decide
example : closesByBeta (.quote (.nat 17)) ⟨[r], []⟩ = true := by decide
example : closesByBeta notNil ⟨[], [s]⟩ = true := by decide
example : closesByBeta ifNil ⟨[r], [s]⟩ = true := by decide
example : closesByBeta (binary "EQUAL" nilTerm nilTerm) ⟨[], []⟩ = true := by decide
example : closesByBeta (binary "IFF" nilTerm nilTerm) ⟨[], []⟩ = true := by decide

private def contradiction : EqTrace.Tree :=
  .node .negativeIff ⟨nilTerm, truthTerm, true⟩ []

private def closesByContradiction (box : Hypbox) : Bool :=
  let step := CcStep.mk q box (.contradiction contradiction)
  ruleLevel.check ctx (proofInput [step] step.originalGoal []) == some step.originalGoal

example : closesByContradiction ⟨[r, notNil], []⟩ = true := by decide
example : closesByContradiction ⟨[], [ifNil, s]⟩ = true := by decide
example : closesByContradiction ⟨[r], [ifNil, s]⟩ = true := by decide
example : closesByContradiction ⟨[r], [s]⟩ = false := by decide
example : closesByContradiction ⟨[truthTerm], []⟩ = false := by decide

private def forceTrace : Trace :=
  .leaf ⟨⟨[], [q]⟩, r, truthTerm, true⟩ .force

private def closedStep : CcStep := ⟨r, forceTrace.header.box, .rewrite forceTrace⟩
private def earlierStep : CcStep := betaStep q ⟨[r], []⟩
private def chained : RuleAppeal :=
  proofInput [closedStep, earlierStep] earlierStep.originalGoal [forceTrace.formula]

example : ruleLevel.check (withPremises [forceTrace.formula]) chained =
    some earlierStep.originalGoal := by decide
example : (ruleLevel.check ctx chained).isNone = true := by decide
example : ({ chained with payload := .ccsteps [earlierStep, closedStep] }).sourceGuard
    (withPremises [forceTrace.formula]) = false := by decide
example : ({ chained with children := [leaf (literal r)] }).sourceGuard ctx = false := by decide
example : ({ chained with conclusion := literal r }).sourceGuard ctx = false := by decide

private def traceInput (trace : Trace) (premises : List Formula) : RuleAppeal :=
  ⟨"RW.COMPILE-TRACE", trace.formula, premises.map leaf, .compileTrace trace⟩

example : ruleLevel.check (withPremises [forceTrace.formula])
    (traceInput forceTrace [forceTrace.formula]) = some forceTrace.formula := by decide
example : (Trace.leaf { forceTrace.header with rhs := q } .force).guard ctx = false := by decide
example : (Trace.leaf { forceTrace.header with iffp := false } .force).guard ctx = false := by decide
example : (Trace.leaf { (beta q ⟨[], []⟩).header with rhs := r } .beta).guard ctx = false := by decide
example : (Trace.leaf { forceTrace.header with lhs := binary "UNDECLARED" q r } .force).guard ctx =
    false := by decide

example : (chained.sourceGuard (withPremises [forceTrace.formula])) = true := by decide
example : (ruleLevel.check
    { withPremises [forceTrace.formula] with
      theorems := [forceTrace.formula, iffTWhenNotNil, transitivityOfIff, notTOrNotNil, iffFromPequal] }
    chained).isNone = true := by decide

private def noRewrite (iffp : Bool) : Trace :=
  .leaf ⟨⟨[r], [s]⟩, q, q, iffp⟩ .fail

example : (ruleLevel.check ctx (traceInput (noRewrite true) [])).isSome = true := by decide
example : (ruleLevel.check ctx (traceInput (noRewrite false) [])).isSome = true := by decide
example : (ruleLevel.check ctx (traceInput (beta q ⟨[r], [s]⟩ false) [])).isSome =
    true := by decide

example : (proofInput
    [⟨forceTrace.header.lhs, ⟨[], []⟩, .rewrite forceTrace⟩]
    forceTrace.formula [forceTrace.formula]).sourceGuard ctx = false := by decide
example : (Trace.leaf forceTrace.header .fail).guard ctx = false := by decide
example : ({ chained with method := "RW.COMPILE-TRACE" }).sourceGuard ctx = false := by decide

example : Level1.Derives (withPremises [forceTrace.formula]) earlierStep.originalGoal :=
  ruleLevel_contract (by
    change ruleLevel.check (withPremises [forceTrace.formula]) chained = some earlierStep.originalGoal
    decide)

private def transStep (iffp : Bool) (box : Hypbox) : TransitivityStep :=
  ⟨⟨box, q, s, iffp⟩, ⟨box, q, r, iffp⟩, ⟨box, r, s, iffp⟩⟩

private def transContext (step : TransitivityStep) : Context :=
  withPremises [relationTransitivity step.target.iffp, step.first.formula, step.second.formula]

private def iffTrans := transStep true ⟨[], []⟩
private def equalTrans := transStep false ⟨[s], [q, r]⟩

example : Level1.level.Accepts (transContext iffTrans)
    (iffTrans.witness (leaf iffTrans.first.formula) (leaf iffTrans.second.formula))
    iffTrans.target.formula :=
  TransitivityStep.witness_accepted (by decide) (by decide) (by decide)
    (Level1.accepts_iff.mpr (by decide)) (Level1.accepts_iff.mpr (by decide))

example : Level1.level.Accepts (transContext equalTrans)
    (equalTrans.witness (leaf equalTrans.first.formula) (leaf equalTrans.second.formula))
    equalTrans.target.formula :=
  TransitivityStep.witness_accepted (by decide) (by decide) (by decide)
    (Level1.accepts_iff.mpr (by decide)) (Level1.accepts_iff.mpr (by decide))

example : ({ equalTrans with first := equalTrans.second, second := equalTrans.first }).sourceGuard ctx =
    false := by decide
example : ({ equalTrans with first := { equalTrans.first with iffp := true } }).sourceGuard ctx =
    false := by decide
example : ({ equalTrans with second := { equalTrans.second with box := ⟨[], []⟩ } }).sourceGuard ctx =
    false := by decide

private def weakenStep : WeakeningStep := ⟨⟨⟨[r], [s]⟩, q, r, true⟩, ⟨⟨[], []⟩, q, r, true⟩⟩

example : Level1.level.Accepts (withPremises [weakenStep.child.formula])
    (weakenStep.witness (leaf weakenStep.child.formula)) weakenStep.target.formula :=
  WeakeningStep.witness_accepted (by decide) (Level1.accepts_iff.mpr (by decide))

example : ({ weakenStep with child := weakenStep.target }).sourceGuard ctx = false := by decide
example : ({ weakenStep with child := { weakenStep.child with rhs := s } }).sourceGuard ctx =
    false := by decide

private def equalConstants : ConstantContradiction :=
  .equalUnequalQuotes ⟨[q], [r]⟩ (.nat 4) (.symbol "A")

private def iffConstants : ConstantContradiction := .iffNilTruth ⟨[], [s]⟩

private def constantContext (step : ConstantContradiction) : Context :=
  withPremises [step.header.formula, step.requiredTheorem]

example : ∃ f proof, equalConstants.header.box.formula = some f ∧
    equalConstants.witness (leaf equalConstants.header.formula) = some proof ∧
    Level1.level.Accepts (constantContext equalConstants) proof f :=
  ConstantContradiction.witness_accepted (by decide) (by decide) (by decide)
    (Level1.accepts_iff.mpr (by decide))

example : ∃ f proof, iffConstants.header.box.formula = some f ∧
    iffConstants.witness (leaf iffConstants.header.formula) = some proof ∧
    Level1.level.Accepts (constantContext iffConstants) proof f :=
  ConstantContradiction.witness_accepted (by decide) (by decide) (by decide)
    (Level1.accepts_iff.mpr (by decide))

example : (ConstantContradiction.equalUnequalQuotes ⟨[q], []⟩ (.nat 4) (.nat 4)).sourceGuard ctx =
    false := by decide
example : (ConstantContradiction.iffNilTruth ⟨[], []⟩).sourceGuard ctx = false := by decide

private def emptyBox : Hypbox := ⟨[], []⟩
private def splitBox : Hypbox := ⟨[q], [s]⟩

private def reflexive (box : Hypbox) (term : Term) (iffp : Bool) : Trace :=
  .leaf ⟨box, term, term, iffp⟩ .fail

private def forcedTrue (box : Hypbox) (term : Term) : Trace :=
  .leaf ⟨box, term, truthTerm, true⟩ .force

private def ifNilTrace (box : Hypbox) (iffp : Bool) : Trace :=
  let condition := beta nilTerm box
  let selected := beta r box iffp
  .specialIf ⟨box, ifTerm condition.header.lhs q selected.header.lhs, r, iffp⟩
    (.nil q) condition selected

private def ifTruthTrace (box : Hypbox) (iffp : Bool) (value : Object) : Trace :=
  let condition := beta (.quote value) box
  let selected := beta r box iffp
  .specialIf ⟨box, ifTerm condition.header.lhs selected.header.lhs q, r, iffp⟩
    (.truth q value) condition selected

private def negIfTrace (box : Hypbox) (iffp : Bool) : Trace :=
  .negativeIf ⟨box, ifTerm q nilTerm truthTerm, notTerm q, iffp⟩ q

private def notTrace (box : Hypbox) (iffp : Bool) (arg : Term) : Trace :=
  let child := beta arg box
  .not ⟨box, notTerm child.header.lhs, notResult arg, iffp⟩ child (.cons .truth (.nat 9))

private def checks (trace : Trace) : Bool :=
  ruleLevel.check ctx (traceInput trace []) == some trace.formula

example : checks (ifNilTrace emptyBox true) = true := by decide
example : checks (ifNilTrace splitBox false) = true := by decide
example : checks (ifTruthTrace emptyBox false (.nat 0)) = true := by decide
example : checks (ifTruthTrace splitBox true (.symbol "YES")) = true := by decide
example : (ifTruthTrace splitBox true .nil).guard ctx = false := by decide
example : checks (negIfTrace emptyBox false) = true := by decide
example : checks (negIfTrace splitBox true) = true := by decide
example : checks (notTrace splitBox false truthTerm) = true := by decide
example : checks (notTrace emptyBox true nilTerm) = true := by decide
example : checks (notTrace splitBox true (.quote (.nat 17))) = true := by decide
example : checks (notTrace emptyBox false q) = true := by decide
example :
    (Trace.not ⟨emptyBox, notTerm q, nilTerm, true⟩ (reflexive emptyBox q true) .nil).guard ctx =
      false := by decide

private def equalChain : Trace :=
  let first := negIfTrace splitBox false
  let second := reflexive splitBox first.header.rhs false
  .transitivity first.header first second

example : (ruleLevel.check
    { ctx with theorems := relationTransitivity false :: ctx.theorems }
    (traceInput equalChain []) == some equalChain.formula) = true := by decide

private def orderedTrace : Trace :=
  let first := forcedTrue emptyBox q
  let second := forcedTrue emptyBox r
  let last := forcedTrue emptyBox truthTerm
  let ifTrace := Trace.specialIf ⟨emptyBox, ifTerm q r s, truthTerm, true⟩
    (.truth s .truth) first second
  let composed := Trace.transitivity ifTrace.header ifTrace last
  .weakening { composed.header with box := splitBox } composed

private def orderedGoals : List Formula :=
  [r, q, truthTerm].map fun term => (forcedTrue emptyBox term).formula

example : orderedTrace.forced = orderedGoals := by decide
example : (traceInput orderedTrace orderedGoals.reverse).sourceGuard
    (withPremises orderedGoals) = false := by decide
example : ruleLevel.check (withPremises orderedGoals) (traceInput orderedTrace orderedGoals) =
    some orderedTrace.formula := by decide

private def duplicateTrace : Trace :=
  let leaf := forcedTrue emptyBox truthTerm
  .transitivity leaf.header (.transitivity leaf.header leaf leaf) leaf

example : duplicateTrace.forced =
    List.replicate 3 (forcedTrue emptyBox truthTerm).formula := by decide
example : (traceInput duplicateTrace [(forcedTrue emptyBox truthTerm).formula]).sourceGuard ctx =
    true := by decide

private def recursiveCcStep : CcStep :=
  ⟨orderedTrace.header.lhs, splitBox, .rewrite orderedTrace⟩

example : ruleLevel.check (withPremises orderedGoals)
    (proofInput [recursiveCcStep] recursiveCcStep.originalGoal orderedGoals) =
    some recursiveCcStep.originalGoal := by decide

private def noIfFacts : Context :=
  { ctx with theorems := ctx.theorems.filter (· != ifSpecialcaseSchema true false) }

example : (traceInput (ifNilTrace emptyBox true) []).sourceGuard noIfFacts = true := by decide
example : (ruleLevel.check noIfFacts (traceInput (ifNilTrace emptyBox true) [])).isNone =
    true := by decide

private def openForcedTrace : Trace :=
  .specialIf ⟨splitBox, ifTerm q r s, r, true⟩ (.truth s .truth)
    (forcedTrue splitBox q) (reflexive splitBox r true)

private def openForcedStep : CcStep :=
  ⟨openForcedTrace.header.lhs, splitBox, .rewrite openForcedTrace⟩

private def openPremises : List Formula :=
  [.por (literal q) (.por (literal r) (literal s)), (forcedTrue splitBox q).formula]

example : (ccstepPremises openForcedStep []).ordered = openPremises := by decide

example : (compileCcsteps (withPremises openPremises) openForcedStep []
    (openPremises.reverse.map leaf)).isNone = true := by decide

private theorem fixtureArities (premises : List Formula) : TraceArities (withPremises premises) :=
  ⟨rfl, rfl, rfl, rfl⟩

private theorem literalFacts (premises : List Formula) :
    LiteralSubstitutionFacts (withPremises premises) := by
  constructor <;> exact List.mem_append_right _ (by decide)

private theorem openForcedFacts : openForcedStep.rewriteFacts (withPremises openPremises) := by
  refine ⟨⟨⟨by decide, fun _ => ⟨by decide, by decide⟩⟩, trivial, ?_⟩,
    literalFacts _, ?_⟩
  · change relationReflexivity true ∈ (withPremises openPremises).theorems
    decide
  · intro obviousRhs
    have no : obvious r = false := by decide
    simp only [openForcedTrace, Trace.header, no, Bool.false_eq_true] at obviousRhs

example : ∃ proof, compileCcsteps (withPremises openPremises) openForcedStep []
    (openPremises.map leaf) = some proof ∧
    Level1.level.Accepts (withPremises openPremises) proof openForcedStep.originalGoal :=
  compileCcsteps_of_guard (by decide) (fixtureArities _) (by
    intro step mem
    have eq : step = openForcedStep := by simpa using mem
    exact eq.symm ▸ openForcedFacts) (by decide)

private def closedPremises : List Formula := [forceTrace.formula]
private def priorStep : CcStep := betaStep earlierStep.term ⟨[], [r]⟩

example : (ccstepPremises closedStep [earlierStep, priorStep]).ordered = closedPremises := by decide

private theorem closedFacts : closedStep.rewriteFacts (withPremises closedPremises) :=
  ⟨trivial, literalFacts _, fun _ => ⟨.truth, rfl, by
    change literal truthTerm ∈ (withPremises closedPremises).axioms
    decide⟩⟩

private theorem betaFacts {rhs : Term} {box : Hypbox} (nonObvious : obvious rhs = false) :
    (betaStep rhs box).rewriteFacts (withPremises closedPremises) := by
  refine ⟨?_, literalFacts _, ?_⟩
  · change iffFromPequal ∈ (withPremises closedPremises).theorems
    decide
  · intro obviousRhs
    simp only [beta, Trace.header, nonObvious, Bool.false_eq_true] at obviousRhs

example : ∃ proof, compileCcsteps (withPremises closedPremises) closedStep [earlierStep, priorStep]
    (closedPremises.map leaf) = some proof ∧
    Level1.level.Accepts (withPremises closedPremises) proof priorStep.originalGoal :=
  compileCcsteps_of_guard (by decide) (fixtureArities _) (by
    intro step mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl
    · exact closedFacts
    · exact betaFacts (by decide)
    · exact betaFacts (by decide)) (by decide)

private def equalRoles : RulePremises Formula := ⟨some forceTrace.formula, [forceTrace.formula]⟩
private def forcedAxiom : Level1.Appeal := .node .axiom forceTrace.formula [] .none

/-- Slot selection is positional even when a residual and a force have the
same formula. -/
example : forceTrace.compile ctx (equalRoles.split [leaf forceTrace.formula, forcedAxiom]).2 =
    some forcedAxiom := rfl

example : forceTrace.compile ctx [forcedAxiom, leaf forceTrace.formula] = some forcedAxiom := rfl

#print axioms RulePremises.split_claims
#print axioms compileCcsteps_spec
#print axioms compileCcsteps_of_guard

private def forcedArgument (condition : Term) (selected : Trace) : Trace :=
  let h := selected.header
  .specialIf {h with lhs := ifTerm condition h.lhs nilTerm}
    (.truth nilTerm .truth) (forcedTrue h.box condition) selected

-- The first child contributes two goals, and S occurs in two different children.
private def congruenceChildren : List Trace :=
  let base := reflexive splitBox q false
  [forcedArgument q (forcedArgument r base), forcedArgument s base,
    forcedArgument truthTerm (forcedArgument s base)]

private def congruenceTrace (head : Congruence.Head) (box : Hypbox) (iffp : Bool)
    (children : List Trace) : Trace :=
  let lhs := head.apply (Arguments.ofList (children.map (·.header.lhs)))
  let rhs := head.apply (Arguments.ofList (children.map (·.header.rhs)))
  .congruence ⟨box, lhs, rhs, iffp⟩ head.kind children

private def namedCongruence (iffp : Bool) : Trace :=
  congruenceTrace (.named "F") splitBox iffp congruenceChildren

private def lambdaCongruence (iffp : Bool) : Trace :=
  congruenceTrace (.lambda ["X", "Y", "Z"] (.var "Y")) splitBox iffp congruenceChildren

private def congruenceGoals : List Formula :=
  [r, q, truthTerm, s].map fun term => (forcedTrue splitBox term).formula

private def congruenceContext : Context :=
  { withPremises (Congruence.iffFromEqual :: congruenceGoals) with
    arities := [("F", 3), ("ZERO", 0)] ++ ctx.arities
    axioms := Congruence.equalWhenDiff :: ctx.axioms }

example : (namedCongruence true).method = "EQUIV-BY-ARGS" := by decide
example : (lambdaCongruence true).method = "LAMBDA-EQUIV-BY-ARGS" := by decide
example : (namedCongruence true).forced =
    [r, q, s, truthTerm, s].map (fun term => (forcedTrue splitBox term).formula) := by decide
example : keepLast (lambdaCongruence true).forced = congruenceGoals := by decide
example : ((Trace.compileList congruenceContext (congruenceGoals.map leaf) congruenceChildren).map
    (List.map Level1.Appeal.claim)) = some (congruenceChildren.map Trace.formula) := by decide

private def checksCongruence (trace : Trace) (goals : List Formula) : Bool :=
  ruleLevel.check congruenceContext (traceInput trace goals) == some trace.formula

example : checksCongruence (namedCongruence false) congruenceGoals = true := by decide
example : checksCongruence (namedCongruence true) congruenceGoals = true := by decide
example : checksCongruence (lambdaCongruence false) congruenceGoals = true := by decide
example : checksCongruence (lambdaCongruence true) congruenceGoals = true := by decide
private def namedNullary : Trace := congruenceTrace (.named "ZERO") emptyBox false []

example : ∃ proof, namedNullary.compile congruenceContext [] = some proof ∧
    (traceInput namedNullary []).lower congruenceContext = some proof ∧
    Level1.level.Accepts congruenceContext proof namedNullary.formula := by
  apply compile_trace_lower (trace := namedNullary) (input := traceInput namedNullary [])
  · rfl
  · decide
  · exact ⟨by decide, by decide, by decide, by decide⟩
  · refine ⟨⟨by decide, ?_, ?_, ?_⟩, trivial⟩
    · intro nonempty
      exact (nonempty rfl).elim
    · intro mode
      cases mode
    · intro kind
      cases kind
  · decide
example : checksCongruence (congruenceTrace (.lambda [] truthTerm) emptyBox true []) [] = true := by decide
example : (traceInput (namedCongruence true) congruenceGoals.reverse).sourceGuard
    congruenceContext = false := by decide
example : (traceInput (lambdaCongruence true) (congruenceGoals ++ [(forcedTrue splitBox r).formula])).sourceGuard
    congruenceContext = false := by decide

example : (Trace.congruence (namedCongruence true).header .equivByArgs
    congruenceChildren.reverse).guard congruenceContext = false := by decide
example : (congruenceTrace (.lambda ["X"] (.var "X")) splitBox true
    [reflexive splitBox q true]).guard congruenceContext = false := by decide

private def malformedArgument : Trace :=
  .leaf (forcedArgument q (reflexive splitBox r false)).header .fail

example : (congruenceTrace (.lambda ["X"] (.var "X")) splitBox false
    [malformedArgument]).guard congruenceContext = false := by decide

private def congruenceWithoutIff : Context :=
  {congruenceContext with theorems := congruenceContext.theorems.filter (· != Congruence.iffFromEqual)}

example : (traceInput (namedCongruence true) congruenceGoals).sourceGuard congruenceWithoutIff =
    true := by decide
example : (ruleLevel.check congruenceWithoutIff (traceInput (namedCongruence true) congruenceGoals)).isNone =
    true := by decide

private def congruenceCcStep : CcStep :=
  let trace := congruenceTrace (.lambda ["X"] (.var "X")) splitBox true
    [forcedArgument q (reflexive splitBox r false)]
  ⟨trace.header.lhs, splitBox, .rewrite trace⟩

set_option maxRecDepth 4096 in
example : (let premises := congruenceCcStep.residualGoal.toList ++ keepLast congruenceCcStep.forcedGoals
    let context := {congruenceContext with theorems := premises ++ congruenceContext.theorems}
    ruleLevel.check context (proofInput [congruenceCcStep] congruenceCcStep.originalGoal premises)) =
    some congruenceCcStep.originalGoal := by decide

#print axioms hypbox_formed
#print axioms relation_formed
#print axioms Silmaril.Milawa.Level8.Inference.term_syntax_of_atbl
#print axioms Silmaril.Milawa.Level8.Inference.commutativity
#print axioms Silmaril.Milawa.Level8.Inference.checked_theorem
#print axioms Silmaril.Milawa.Level8.Inference.add_hypbox
#print axioms Silmaril.Milawa.Level8.Inference.base_eval
#print axioms WeakeningStep.witness_accepted
#print axioms TransitivityStep.witness_accepted
#print axioms ConstantContradiction.witness_accepted
#print axioms Silmaril.Milawa.Level8.Inference.consume_checked
#print axioms Silmaril.Milawa.Level8.Inference.checked_theoremInstance
#print axioms Silmaril.Milawa.Level8.Inference.not_t_from_nil
#print axioms Trace.guard_header
#print axioms Trace.congruence_guard_iff
#print axioms mem_mergeForced
#print axioms Trace.compile_accepted
#print axioms compile_trace_lower
#print axioms failWitness_accepted
#print axioms betaWitness_accepted
#print axioms ifWitness_accepted
#print axioms notWitness_accepted
#print axioms negativeIfWitness_accepted
#print axioms Silmaril.Milawa.Level8.Inference.relation_from_pequal
#print axioms Silmaril.Milawa.Level8.Inference.commute_pequal
#print axioms Silmaril.Milawa.Level8.Inference.transitive_pequal
#print axioms Silmaril.Milawa.Level8.Inference.quote_non_nil
#print axioms Silmaril.Milawa.Level8.Inference.beta_reduction
#print axioms Silmaril.Milawa.Level8.Inference.checked_axiomInstance
#print axioms ccstep_contradiction_guard_iff
#print axioms ccstep_contradiction_witness
#print axioms ccstep_contradiction_lower
#print axioms compatibleFrom_iff
#print axioms ccsteps_guard_iff
#print axioms compile_trace_guard_iff
#print axioms forced_mem
#print axioms accepts_iff
#print axioms lower_spec
#print axioms ruleLevel_refines
#print axioms ruleLevel_contract
#print axioms source_guard_of_accepts
