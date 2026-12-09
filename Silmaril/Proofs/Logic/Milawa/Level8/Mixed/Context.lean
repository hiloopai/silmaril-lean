module

public import Silmaril.Logic.Milawa.Level8.Mixed.Defs
import Silmaril.Logic.Milawa.Level8.ObviousTerm.Thms
import Silmaril.Logic.Milawa.Level8.Thms
import Silmaril.Logic.Milawa.Level8.Wrapper.Thms
import Silmaril.Logic.Milawa.ClauseRules.Level7.Context.Thms
import all Silmaril.Logic.Milawa.Level8.Mixed.Defs
import all Silmaril.Logic.Milawa.Defs
import all Silmaril.Logic.Milawa.Level8.TraceStep.Defs
import all Silmaril.Logic.Milawa.Level8.RewriteIf.Defs
import all Silmaril.Logic.Milawa.Level8.Inference.Defs
import all Silmaril.Logic.Milawa.Level8.Witness.Defs

public section

namespace Silmaril.Milawa.Level8.Mixed.Proofs

open Inference (notTOrNotNil)

theorem localSourceContext {ctx : Context} (ready : Wrapper.SourceContext ctx)
    (defs : List Definition) : Wrapper.SourceContext (localContext ctx defs) :=
  ⟨ready.hasAxiom, ready.hasTheorem, ⟨ready.arities.notArity, ready.arities.equalArity,
    ready.arities.iffArity, ready.arities.ifArity⟩⟩

theorem traceArities {ctx : Context} (ready : Wrapper.SourceContext ctx) :
    TraceArities ctx :=
  ⟨ready.arities.equalArity, ready.arities.iffArity, ready.arities.ifArity, ready.arities.notArity⟩

private theorem sourceAxiom {ctx : Context} (ready : Wrapper.SourceContext ctx)
    {formula : Formula} (registered : formula ∈ Wrapper.Source.axiomGates) : formula ∈ ctx.axioms :=
  ready.hasAxiom formula registered

private theorem sourceTheorem {ctx : Context} (ready : Wrapper.SourceContext ctx)
    {formula : Formula} (registered : formula ∈ Wrapper.Source.theoremGates) : formula ∈ ctx.theorems :=
  ready.hasTheorem formula registered

private theorem conversion {ctx : Context} (ready : Wrapper.SourceContext ctx) (iffp : Bool) :
    conversionFact ctx iffp := by
  cases iffp
  · exact sourceAxiom ready (by decide +kernel)
  · exact sourceTheorem ready (by decide +kernel)

private theorem groundFacts {ctx : Context} (ready : Wrapper.SourceContext ctx) :
    Ground.ProofFacts ctx :=
  ⟨ready.arities.equalArity, ready.arities.iffArity, ready.arities.ifArity,
    sourceAxiom ready (by decide +kernel),
    sourceTheorem ready (by decide +kernel),
    sourceTheorem ready (by decide +kernel),
    sourceAxiom ready (by decide +kernel),
    sourceTheorem ready (by decide +kernel),
    sourceTheorem ready (by decide +kernel),
    sourceTheorem ready (by decide +kernel),
    sourceAxiom ready (by decide +kernel),
    sourceAxiom ready (by decide +kernel),
    sourceTheorem ready (by decide +kernel)⟩

private theorem congruenceFacts {ctx : Context} (ready : Wrapper.SourceContext ctx)
    (step : Congruence.Step) : step.BuilderFacts ctx :=
  ⟨sourceAxiom ready (by decide +kernel),
    fun _ => ⟨sourceAxiom ready (by decide +kernel), sourceTheorem ready (by decide +kernel)⟩,
    fun _ => sourceTheorem ready (by decide +kernel),
    fun _ => ⟨sourceAxiom ready (by decide +kernel), sourceTheorem ready (by decide +kernel),
      sourceTheorem ready (by decide +kernel)⟩⟩

private theorem ifFacts {ctx : Context} (ready : Wrapper.SourceContext ctx)
    (mode : Bool) (branch : IfBranch) : branch.facts ctx mode := by
  refine ⟨?_, fun _ => ⟨sourceAxiom ready (by decide +kernel), sourceTheorem ready (by decide +kernel)⟩⟩
  cases mode <;> cases branch <;> simp only [IfBranch.truthy] <;>
    exact sourceTheorem ready (by decide +kernel)

private theorem notFacts {ctx : Context} (ready : Wrapper.SourceContext ctx) (mode : Bool) (rhs : Term) :
    NotFacts ctx mode rhs :=
  ⟨conversion ready mode, sourceTheorem ready (by decide +kernel),
    fun _ => ⟨sourceTheorem ready (by decide +kernel), sourceAxiom ready (by decide +kernel),
      sourceTheorem ready (by decide +kernel)⟩,
    fun _ => ⟨sourceTheorem ready (by decide +kernel), sourceAxiom ready (by decide +kernel),
      sourceTheorem ready (by decide +kernel)⟩⟩

private theorem ruleOutputFacts {ctx : Context} (ready : Wrapper.SourceContext ctx)
    (app : RuleTrace.Application) : app.OutputFacts ctx := by
  refine ⟨?_, fun _ => ⟨ready.arities.iffArity, sourceTheorem ready (by decide +kernel)⟩⟩
  change RuleTrace.truthCases app.ruleMode ∈ ctx.theorems
  cases app.ruleMode <;> exact sourceTheorem ready (by decide +kernel)

private theorem ruleHypothesisFacts {ctx : Context} (ready : Wrapper.SourceContext ctx)
    (step : RuleTrace.ConditionalStep) : step.HypothesisFacts ctx :=
  fun _ => ⟨ready.arities.iffArity, ready.arities.notArity, sourceTheorem ready (by decide +kernel)⟩

private theorem rewriteIfFacts {ctx : Context} (ready : Wrapper.SourceContext ctx)
    (step : RewriteIf.Step) : step.Facts ctx := by
  refine ⟨?_, ?_⟩
  · cases step.test.same <;> cases step.target.iffp <;>
      exact sourceTheorem ready (by decide +kernel)
  · cases step.test
    · exact sourceTheorem ready (by decide +kernel)
    · trivial

mutual
  theorem traceFacts {ctx : Context} (ready : Wrapper.SourceContext ctx) (trace : Trace)
      (guard : trace.guard ctx = true) : trace.contextFacts ctx := by
    cases trace with
    | leaf h method =>
      cases method with
      | fail =>
        change relationReflexivity h.iffp ∈ ctx.theorems
        cases h.iffp <;> exact sourceTheorem ready (by decide +kernel)
      | beta => exact conversion ready h.iffp
      | force => trivial
    | transitivity h first second =>
      simp only [Trace.guard, Bool.and_eq_true] at guard
      have fact : relationTransitivity h.iffp ∈ ctx.theorems := by
        cases h.iffp <;> exact sourceTheorem ready (by decide +kernel)
      exact ⟨fact, traceFacts ready first guard.1.1.2, traceFacts ready second guard.1.2⟩
    | weakening _ child =>
      simp only [Trace.guard, Bool.and_eq_true] at guard
      exact traceFacts ready child guard.1.2
    | not h child _ =>
      simp only [Trace.guard, Bool.and_eq_true] at guard
      exact ⟨notFacts ready h.iffp child.header.rhs, traceFacts ready child guard.1.2⟩
    | specialIf h branch condition selected =>
      simp only [Trace.guard, Bool.and_eq_true] at guard
      exact ⟨ifFacts ready h.iffp branch, traceFacts ready condition guard.1.1.2,
        traceFacts ready selected guard.1.2⟩
    | negativeIf h _ =>
      exact ⟨conversion ready h.iffp, sourceAxiom ready (by decide +kernel),
        sourceTheorem ready (by decide +kernel)⟩
    | assumptions _ _ => exact assumptions_facts_of_guard ready.toLevel7.toLevel6 guard
    | ground _ _ => exact groundFacts ready
    | unconditionalRule app => exact ruleOutputFacts ready app
    | conditionalRule app children =>
      simp only [Trace.guard, Bool.and_eq_true] at guard
      exact ⟨ruleOutputFacts ready app, ruleHypothesisFacts ready (conditionalRuleStep app children),
        traceListFacts ready children guard.2⟩
    | unconditionalIfSame h term yes no =>
      simp only [Trace.guard, Bool.and_eq_true] at guard
      exact ⟨rewriteIfFacts ready (rewriteIfStep h (.reflexive term) yes no),
        traceFacts ready yes guard.1.2, traceFacts ready no guard.2⟩
    | rewriteIf h kind test yes no =>
      simp only [Trace.guard, Bool.and_eq_true] at guard
      exact ⟨rewriteIfFacts ready (rewriteIfStep h (.rewritten kind test.header) yes no),
        traceFacts ready test guard.1.1.2, traceFacts ready yes guard.1.2, traceFacts ready no guard.2⟩
    | congruence h kind children =>
      simp only [Trace.guard, Bool.and_eq_true] at guard
      exact ⟨congruenceFacts ready (congruenceStep h kind children), traceListFacts ready children guard.1.2⟩
  termination_by structural trace

  private theorem traceListFacts {ctx : Context} (ready : Wrapper.SourceContext ctx)
      (children : List Trace) (guard : Trace.guards children ctx = true) :
      Trace.contextFactsList ctx children := by
    cases children with
    | nil => trivial
    | cons child rest =>
      obtain ⟨first, more⟩ := Bool.and_eq_true_iff.mp guard
      exact ⟨traceFacts ready child first, traceListFacts ready rest more⟩
  termination_by structural children
end

theorem literalSubstitutionFacts {ctx : Context} (ready : Wrapper.SourceContext ctx) :
    LiteralSubstitutionFacts ctx :=
  ⟨sourceTheorem ready (by decide +kernel), sourceTheorem ready (by decide +kernel),
    sourceTheorem ready (by decide +kernel), sourceTheorem ready (by decide +kernel)⟩

private theorem nonquotedFacts {ctx : Context} (ready : Wrapper.SourceContext ctx)
    (form : NonquotedObvious) : form.Facts ctx := by
  refine ⟨sourceTheorem ready (by decide +kernel), ?_⟩
  cases form with
  | notNil =>
    exact ⟨ready.arities.ifArity, sourceAxiom ready (by decide +kernel),
      sourceTheorem ready (by decide +kernel)⟩
  | ifNil => trivial
  | equalNil => trivial
  | iffNil => exact sourceTheorem ready (by decide +kernel)

private theorem obviousFacts {ctx : Context} (ready : Wrapper.SourceContext ctx)
    {term : Term} (recognized : obvious term = true) : ObviousFacts ctx term := by
  by_cases negative : negativeNil term = true
  · obtain ⟨form, shape⟩ := (negativeNil_iff term).mp negative
    simpa [ObviousFacts, negative] using
      (show ∃ form : NonquotedObvious, term = form.term ∧ form.Facts ctx from
        ⟨form, shape, nonquotedFacts ready form⟩)
  · have quoted : ∃ value, term = .quote value := by
      cases term with
      | quote value => exact ⟨value, rfl⟩
      | var _ | call _ _ | lambda _ _ _ => exact False.elim (negative recognized)
    obtain ⟨value, rfl⟩ := quoted
    refine ⟨value, rfl, ?_⟩
    unfold QuotedFacts
    split
    · exact sourceAxiom ready (by decide +kernel)
    · exact ⟨sourceAxiom ready (by decide +kernel), sourceTheorem ready (by decide +kernel)⟩

theorem rewriteFacts {ctx : Context} (ready : Wrapper.SourceContext ctx)
    {step : CcStep} {trace : Trace} (evidence : step.evidence = .rewrite trace)
    (guard : step.guard ctx = true) : step.rewriteFacts ctx := by
  simp only [CcStep.guard, evidence, Bool.and_eq_true] at guard
  rw [CcStep.rewriteFacts, evidence]
  exact ⟨traceFacts ready trace guard.2.2, literalSubstitutionFacts ready, obviousFacts ready⟩

end Silmaril.Milawa.Level8.Mixed.Proofs
