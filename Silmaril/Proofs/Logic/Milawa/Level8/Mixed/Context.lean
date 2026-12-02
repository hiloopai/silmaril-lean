module

public import Silmaril.Logic.Milawa.Level8.Mixed.Defs
import Silmaril.Logic.Milawa.Level8.ObviousTerm.Thms
import Silmaril.Logic.Milawa.Level8.Thms
import Silmaril.Logic.Milawa.Level8.Wrapper.Thms
import Silmaril.Logic.Milawa.ClauseRules.Level7.Thms
import all Silmaril.Logic.Milawa.Level8.Mixed.Defs
import all Silmaril.Logic.Milawa.Defs
import all Silmaril.Logic.Milawa.Level8.TraceStep.Defs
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

theorem assumptionsInputsOk_iff (ctx : Context) (h : TraceHeader) (extras : EqTrace.Tree) :
    assumptionsInputsOk ctx h extras = true ↔ AssumptionsFacts ctx h extras := by
  cases recipe : assumptionsRecipe h extras <;> simp [assumptionsInputsOk, AssumptionsFacts, recipe]

theorem contradictionInputsOk_iff (ctx : Context) (box : Hypbox) (extras : EqTrace.Tree) :
    contradictionInputsOk ctx box extras = true ↔ CcStepContradictionFacts ctx box extras := by
  cases recipe : ccstepRefutation box extras with
  | none => simp [contradictionInputsOk, CcStepContradictionFacts, recipe]
  | some result =>
    obtain ⟨goal, selected⟩ := result
    simp only [contradictionInputsOk, CcStepContradictionFacts, recipe]
    constructor
    · intro checked target candidate eq
      cases Option.some.inj eq
      exact checked
    · intro checked
      exact checked selected rfl

theorem assumptions_inputs_of_guard {ctx : Context} (ready : Wrapper.SourceContext ctx)
    {h : TraceHeader} {extras : EqTrace.Tree} (guard : (Trace.assumptions h extras).guard ctx = true) :
    assumptionsInputsOk ctx h extras = true :=
  (assumptionsInputsOk_iff ctx h extras).mpr (assumptions_facts_of_guard ready.toLevel7.toLevel6 guard)

theorem contradiction_inputs_of_guard {ctx : Context} (ready : Wrapper.SourceContext ctx)
    {term : Term} {box : Hypbox} {extras : EqTrace.Tree}
    (guard : (CcStep.mk term box (.contradiction extras)).guard ctx = true) :
    contradictionInputsOk ctx box extras = true :=
  (contradictionInputsOk_iff ctx box extras).mpr
    (ccstep_contradiction_facts_of_guard ready.toLevel7.toLevel6 guard)

mutual
  theorem trace_inputs_of_guard {ctx : Context} (ready : Wrapper.SourceContext ctx)
      (trace : Trace) (guard : trace.guard ctx = true) : traceInputsOk ctx trace = true := by
    cases trace with
    | leaf | negativeIf | ground => rfl
    | transitivity _ first second =>
      simp only [Trace.guard, Bool.and_eq_true] at guard
      exact Bool.and_eq_true_iff.mpr
        ⟨trace_inputs_of_guard ready first guard.1.1.2, trace_inputs_of_guard ready second guard.1.2⟩
    | specialIf _ _ first second =>
      simp only [Trace.guard, Bool.and_eq_true] at guard
      exact Bool.and_eq_true_iff.mpr
        ⟨trace_inputs_of_guard ready first guard.1.1.2, trace_inputs_of_guard ready second guard.1.2⟩
    | weakening _ child =>
      exact trace_inputs_of_guard ready child (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp guard).1).2
    | not _ child _ =>
      exact trace_inputs_of_guard ready child (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp guard).1).2
    | assumptions => exact assumptions_inputs_of_guard ready guard
    | congruence _ _ children =>
      simp only [Trace.guard, Bool.and_eq_true] at guard
      exact trace_list_inputs_of_guard ready children guard.1.2
  termination_by structural trace

  private theorem trace_list_inputs_of_guard {ctx : Context} (ready : Wrapper.SourceContext ctx)
      (children : List Trace) (guard : Trace.guards children ctx = true) :
      traceListInputsOk ctx children = true := by
    cases children with
    | nil => rfl
    | cons child rest =>
      obtain ⟨head, tail⟩ := Bool.and_eq_true_iff.mp guard
      exact Bool.and_eq_true_iff.mpr
        ⟨trace_inputs_of_guard ready child head, trace_list_inputs_of_guard ready rest tail⟩
  termination_by structural children
end

theorem ccstep_inputs_of_guard {ctx : Context} (ready : Wrapper.SourceContext ctx)
    {step : CcStep} (guard : step.guard ctx = true) : ccstepInputsOk ctx step = true := by
  obtain ⟨term, box, evidence⟩ := step
  cases evidence with
  | rewrite trace =>
    simp only [CcStep.guard, Bool.and_eq_true] at guard
    exact trace_inputs_of_guard ready trace guard.2.2
  | contradiction extras => exact contradiction_inputs_of_guard ready guard

mutual
  theorem traceFacts {ctx : Context} (ready : Wrapper.SourceContext ctx) (trace : Trace)
      (checked : traceInputsOk ctx trace = true) : trace.contextFacts ctx := by
    cases trace with
    | leaf h method =>
      cases method with
      | fail =>
        change relationReflexivity h.iffp ∈ ctx.theorems
        cases mode : h.iffp
        · exact sourceTheorem ready (by decide +kernel :
            relationReflexivity false ∈ Wrapper.Source.theoremGates)
        · exact sourceTheorem ready (by decide +kernel :
            relationReflexivity true ∈ Wrapper.Source.theoremGates)
      | beta => exact conversion ready h.iffp
      | force => trivial
    | transitivity h first second =>
      obtain ⟨left, right⟩ := Bool.and_eq_true_iff.mp checked
      have fact : relationTransitivity h.iffp ∈ ctx.theorems := by
        cases mode : h.iffp
        · exact sourceTheorem ready (by decide +kernel :
            relationTransitivity false ∈ Wrapper.Source.theoremGates)
        · exact sourceTheorem ready (by decide +kernel :
            relationTransitivity true ∈ Wrapper.Source.theoremGates)
      exact ⟨fact, traceFacts ready first left, traceFacts ready second right⟩
    | weakening _ child => exact traceFacts ready child checked
    | specialIf h branch condition selected =>
      obtain ⟨first, second⟩ := Bool.and_eq_true_iff.mp checked
      exact ⟨ifFacts ready h.iffp branch, traceFacts ready condition first, traceFacts ready selected second⟩
    | not h child _ => exact ⟨notFacts ready h.iffp child.header.rhs, traceFacts ready child checked⟩
    | negativeIf h _ =>
      exact ⟨conversion ready h.iffp, sourceAxiom ready (by decide +kernel),
        sourceTheorem ready (by decide +kernel)⟩
    | assumptions h extras => exact (assumptionsInputsOk_iff ctx h extras).mp checked
    | ground _ _ => exact groundFacts ready
    | congruence h kind children =>
      exact ⟨congruenceFacts ready (congruenceStep h kind children), traceListFacts ready children checked⟩
  termination_by structural trace

  private theorem traceListFacts {ctx : Context} (ready : Wrapper.SourceContext ctx)
      (children : List Trace) (checked : traceListInputsOk ctx children = true) :
      Trace.contextFactsList ctx children := by
    cases children with
    | nil => trivial
    | cons child rest =>
      obtain ⟨first, more⟩ := Bool.and_eq_true_iff.mp checked
      exact ⟨traceFacts ready child first, traceListFacts ready rest more⟩
  termination_by structural children
end

private theorem literalSubstitutionFacts {ctx : Context} (ready : Wrapper.SourceContext ctx) :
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
    (checked : ccstepInputsOk ctx step = true) : step.rewriteFacts ctx := by
  rw [ccstepInputsOk, evidence] at checked
  rw [CcStep.rewriteFacts, evidence]
  exact ⟨traceFacts ready trace checked, literalSubstitutionFacts ready, obviousFacts ready⟩

end Silmaril.Milawa.Level8.Mixed.Proofs
