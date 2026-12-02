module

import Silmaril.Logic.Milawa.Level8.Thms
import all Silmaril.Logic.Milawa.Level8.TraceStep.Defs
import all Silmaril.Logic.Milawa.Level8.Witness.Defs
meta import Silmaril.Logic.Milawa.Defs
meta import Silmaril.Logic.Milawa.Level1.Defs
meta import Silmaril.Logic.Milawa.Level8.Defs
meta import Silmaril.Logic.Milawa.Level8.Witness.Defs

namespace Silmaril.Milawa.Level8

private def number (n : Nat) : Term := .quote (.nat n)

private def increment : Definition :=
  ⟨"INC", ["X"], binary "+" (.var "X") (number 1)⟩

private def ctx : Context where
  arities := Ground.initialArities ++ [("IFF", 2), ("NOT", 1), ("INC", 1), ("F", 2)]
  definitions := [increment]
  axioms := [increment.equation, equalWhenSame, pequalReflexivity,
    Ground.ifWhenNil, Ground.ifWhenNonNil, literal truthTerm, Congruence.equalWhenDiff]
  theorems := [Inference.notTOrNotNil, pequalCommutativity, transitivityOfPequal,
    iffFromPequal, Ground.substituteIntoNotPequal, Ground.iffTWhenNonNil, iffTWhenNotNil, iffTWhenNil,
    relationTransitivity true, Congruence.iffFromEqual, EqTrace.notWhenNil,
    EqTrace.relationNilOrTruth false, EqTrace.relationSymmetry false]

private def x : Term := .var "A"
private def y : Term := .var "B"
private def box : Hypbox := ⟨[notTerm (binary "EQUAL" x y)], [.var "R"]⟩

private def lhs : Term := .call "INC" (.ofList [number 4])

private def equalGround : Trace := .ground ⟨box, lhs, number 5, false⟩ 2
private def iffGround : Trace := .ground ⟨box, lhs, truthTerm, true⟩ 2

private def checkedFact (claim : Formula) : Level1.Appeal := .node .theorem claim [] .none

private def traceInput (trace : Trace) (forced : List Level1.Appeal := []) : RuleAppeal :=
  ⟨"RW.COMPILE-TRACE", trace.formula, forced, .compileTrace trace⟩

private def checks (context : Context) (input : RuleAppeal) : Bool :=
  (ruleLevel.check context input == some input.conclusion) &&
    match input.lower context with
    | some proof => Level1.level.check context proof == some input.conclusion
    | none => false

#guard checks ctx (traceInput equalGround)
#guard checks ctx (traceInput iffGround)
#guard !(traceInput (.ground iffGround.header 1)).sourceGuard ctx
#guard !(traceInput (.ground {iffGround.header with rhs := number 5} 2)).sourceGuard ctx

private def dead : Context := {ctx with axioms := ctx.axioms.filter (· != increment.equation)}
#guard !(traceInput equalGround).sourceGuard dead

private def missingRecipe : Context :=
  {ctx with theorems := ctx.theorems.filter (· != Ground.substituteIntoNotPequal)}
#guard (traceInput iffGround).sourceGuard missingRecipe
#guard ((traceInput iffGround).candidate missingRecipe).isNone

private def fromAssumptions : Trace :=
  .assumptions ⟨box, y, x, false⟩ (.node .primary ⟨x, y, false⟩ [])

private def joinedHeader : TraceHeader := ⟨box, binary "F" lhs y, binary "F" (number 5) x, true⟩
private def joined : Trace := .congruence joinedHeader .equivByArgs [equalGround, fromAssumptions]

-- GROUND and the reversed EqTrace are compiled as ordered EQUAL children.
#guard checks ctx (traceInput joined)
#guard joined.forced.isEmpty
#guard !(Trace.congruence joinedHeader .equivByArgs [fromAssumptions, equalGround]).guard ctx

private def forceTruth : Trace := .leaf ⟨box, truthTerm, truthTerm, true⟩ .force
private def transitive : Trace := .transitivity iffGround.header iffGround forceTruth
private def forceCtx : Context := {ctx with theorems := forceTruth.formula :: ctx.theorems}

#guard checks forceCtx (traceInput transitive [checkedFact forceTruth.formula])
#guard !(traceInput transitive [checkedFact iffGround.formula, checkedFact forceTruth.formula]).sourceGuard forceCtx

private def closed : CcStep := ⟨lhs, box, .rewrite iffGround⟩

#guard checks ctx (ccstepsAppeal closed [] [])
#guard !(ccstepsAppeal closed [] [checkedFact iffGround.formula]).sourceGuard ctx

private def contradictionBox : Hypbox := ⟨[], [notTerm nilTerm, y]⟩
private def contradictionHead : CcStep :=
  ⟨nilTerm, contradictionBox, .contradiction (.node .negativeIff ⟨nilTerm, truthTerm, true⟩ [])⟩

private def groundTail : CcStep :=
  let term := Term.call "CAR" (.ofList [lhs])
  ⟨term, contradictionBox, .rewrite (.ground ⟨contradictionBox, term, nilTerm, true⟩ 2)⟩

private def chainCtx : Context := {ctx with theorems := iffNilTruthContradiction :: ctx.theorems}

-- The ordered fold supplies the residual from the contradiction while the
-- GROUND rewrite still evaluates in the original definition context.
#guard groundTail.residualGoal == some contradictionHead.originalGoal
#guard (ccstepPremises contradictionHead [groundTail]).ordered.isEmpty
#guard checks chainCtx (ccstepsAppeal contradictionHead [groundTail] [])

private theorem recipe : Ground.ProofFacts ctx := by
  constructor <;> first | rfl | simp [ctx]

private theorem arities : TraceArities ctx := ⟨by decide, by decide, by decide, by decide⟩

example (guard : (traceInput equalGround).sourceGuard ctx = true) :
    ∃ proof, equalGround.compile ctx [] = some proof ∧
    (traceInput equalGround).lower ctx = some proof ∧
    Level1.level.Accepts ctx proof equalGround.formula :=
  compile_trace_lower (input := traceInput equalGround) rfl guard arities recipe (by decide)

private theorem closedFacts : closed.rewriteFacts ctx := by
  refine ⟨recipe, ?_, ?_⟩
  · constructor
    · simp [ctx]
    · simp [ctx]
    · change relationTransitivity true ∈ ctx.theorems
      simp [ctx]
    · simp [ctx]
  · intro _
    exact ⟨.truth, rfl, by simp [QuotedFacts, ctx]⟩

example (guard : (ccstepsAppeal closed [] []).sourceGuard ctx = true) :
    ∃ proof, compileCcsteps ctx closed [] [] = some proof ∧
    Level1.level.Accepts ctx proof closed.originalGoal :=
  compileCcsteps_of_guard guard arities (by
    intro step mem
    have eq : step = closed := by simpa using mem
    exact eq.symm ▸ closedFacts) (by decide)

#print axioms Ground.ProofFacts.guard
#print axioms Trace.ground_guard
#print axioms Trace.ground_forced
#print axioms Trace.compile_accepted
#print axioms compile_trace_lower
#print axioms compileCcsteps_of_guard

end Silmaril.Milawa.Level8
