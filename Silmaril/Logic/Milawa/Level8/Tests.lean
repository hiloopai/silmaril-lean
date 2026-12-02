module

import Silmaril.Logic.Milawa.Level8.Thms
import Silmaril.Logic.Milawa.Level8.TraceStep.Thms
import Silmaril.Logic.Milawa.Level8.Inference.Thms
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
      reflexivityOfIff, transitivityOfPequal] }

private def leaf (claim : Formula) : Level1.Appeal :=
  .node .theorem claim [] .none

private def proofInput (steps : List CcStep) (f : Formula) (premises : List Formula) : RuleAppeal :=
  ⟨"RW.CCSTEP-LIST-BLDR", f, premises.map leaf, .ccsteps steps⟩

private def withPremises (premises : List Formula) : Context :=
  { ctx with theorems := premises ++ ctx.theorems }

private def beta (rhs : Term) (box : Hypbox) : Trace :=
  { method := "BETA-REDUCTION"
    box
    lhs := .lambda ["X"] (.var "X") (.cons rhs .nil)
    rhs
    iffp := true }

private def betaStep (rhs : Term) (box : Hypbox) : CcStep :=
  let trace := beta rhs box
  ⟨trace.lhs, box, .rewrite trace⟩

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

private def contradiction : Eqtrace :=
  { method := "NEGATIVE-IFF", lhs := nilTerm, rhs := truthTerm, iffp := true }

private def closesByContradiction (box : Hypbox) : Bool :=
  let step := CcStep.mk q box (.contradiction contradiction)
  ruleLevel.check ctx (proofInput [step] step.originalGoal []) == some step.originalGoal

example : closesByContradiction ⟨[r, notNil], []⟩ = true := by decide
example : closesByContradiction ⟨[], [ifNil, s]⟩ = true := by decide
example : closesByContradiction ⟨[r], [ifNil, s]⟩ = true := by decide
example : closesByContradiction ⟨[r], [s]⟩ = false := by decide
example : closesByContradiction ⟨[truthTerm], []⟩ = false := by decide

private def forceTrace : Trace :=
  { method := "FORCE", box := ⟨[], [q]⟩, lhs := r, rhs := truthTerm, iffp := true }

private def closedStep : CcStep := ⟨r, forceTrace.box, .rewrite forceTrace⟩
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
example : (traceInput { forceTrace with extras := .truth } [forceTrace.formula]).sourceGuard ctx =
    false := by decide
example : (traceInput { forceTrace with subtraces := [.nil] } [forceTrace.formula]).sourceGuard ctx =
    false := by decide
example : (traceInput { forceTrace with rhs := q } [forceTrace.formula]).sourceGuard ctx =
    false := by decide
example : (traceInput { forceTrace with iffp := false } [forceTrace.formula]).sourceGuard ctx =
    false := by decide
example : (traceInput { beta q ⟨[], []⟩ with rhs := r } []).sourceGuard ctx = false := by decide
example : (traceInput { forceTrace with lhs := binary "UNDECLARED" q r }
    [forceTrace.formula]).sourceGuard ctx = false := by decide
example : (traceInput { forceTrace with method := "GROUND" } []).sourceGuard ctx = false := by decide

example : (chained.sourceGuard (withPremises [forceTrace.formula])) = true := by decide
example : (ruleLevel.check
    { withPremises [forceTrace.formula] with
      theorems := [forceTrace.formula, iffTWhenNotNil, transitivityOfIff, notTOrNotNil, iffFromPequal] }
    chained).isNone = true := by decide

private def noRewrite (iffp : Bool) : Trace :=
  { method := "FAIL", box := ⟨[r], [s]⟩, lhs := q, rhs := q, iffp }

example : (ruleLevel.check ctx (traceInput (noRewrite true) [])).isSome = true := by decide
example : (ruleLevel.check ctx (traceInput (noRewrite false) [])).isSome = true := by decide
example : (ruleLevel.check ctx (traceInput { beta q ⟨[r], [s]⟩ with iffp := false } [])).isSome =
    true := by decide

example : (proofInput
    [⟨forceTrace.lhs, ⟨[], []⟩, .rewrite forceTrace⟩]
    forceTrace.formula [forceTrace.formula]).sourceGuard ctx = false := by decide
example : (traceInput { forceTrace with method := "FAIL" } []).sourceGuard ctx = false := by decide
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
#print axioms trace_guard_iff
#print axioms negative_iff_guard_iff
#print axioms compatibleFrom_iff
#print axioms ccsteps_guard_iff
#print axioms compile_trace_guard_iff
#print axioms forced_mem
#print axioms accepts_iff
#print axioms lower_spec
#print axioms ruleLevel_refines
#print axioms ruleLevel_contract
#print axioms source_guard_of_accepts
