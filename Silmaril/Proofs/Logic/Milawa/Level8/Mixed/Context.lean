module

public import Silmaril.Logic.Milawa.Level8.Mixed.Defs
import Silmaril.Logic.Milawa.Level8.ObviousTerm.Thms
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
