module

public import Silmaril.Logic.Milawa.Level8.Witness.Defs
public import Silmaril.Logic.Milawa.Level8.TraceStep.Thms
public import Silmaril.Logic.Milawa.Level1.Thms
public import Silmaril.Logic.Milawa.Level6.Context.Defs
import Silmaril.Proofs.Logic.Milawa.Level8
import Silmaril.Proofs.Logic.Milawa.Level8.CcStep
import Silmaril.Proofs.Logic.Milawa.Level8.EqTraceCalls

public section

namespace Silmaril.Milawa.Level8

theorem CcStep.transport_residual {ctx : Context} {step : CcStep} {rhs : Term}
    {related residual : Level1.Appeal} (arity : ctx.hasArity "IFF" 2 = true)
    (lhsWF : termAtbl ctx step.term = true) (rhsWF : termAtbl ctx rhs = true)
    (boxWF : step.box.atbl ctx = true) (facts : LiteralSubstitutionFacts ctx)
    (relationOK : Level1.level.Accepts ctx related
      (under step.box.formula (relation true step.term rhs)))
    (residualOK : Level1.level.Accepts ctx residual (under (clause step.box.left)
      (Level1.disjoin (literal rhs) (step.box.right.map literal)))) :
    Level1.level.Accepts ctx (step.transportResidual rhs related residual) step.originalGoal :=
  Proofs.transport_residual arity lhsWF rhsWF boxWF facts relationOK residualOK

theorem ccstep_contradiction_guard_iff (term : Term) (box : Hypbox) (trace : EqTrace.Tree)
    (ctx : Context) :
    (CcStep.mk term box (.contradiction trace)).guard ctx = true ↔
      termAtbl ctx term = true ∧ EqTrace.sourceGuard ctx box trace = true ∧
        EqTrace.contradictionGuard trace.ends = true :=
  Proofs.ccstep_contradiction_guard_iff term box trace ctx

/-- The exact contradiction guard and inherited live tables discharge the
primitive inputs of the selected EqTrace refutation. -/
theorem ccstep_contradiction_facts_of_guard {ctx : Context} (live : Level6.SourceContext ctx)
    {term : Term} {box : Hypbox} {extras : EqTrace.Tree}
    (guard : (CcStep.mk term box (.contradiction extras)).guard ctx = true) :
    CcStepContradictionFacts ctx box extras :=
  Proofs.ccstep_contradiction_facts_of_guard live guard

/-- Build the exact original goal of a contradiction step using the source
guard and the selected EqTrace facts in the same context. -/
theorem ccstep_contradiction_witness {ctx : Context} {term : Term} {box : Hypbox}
    {trace : EqTrace.Tree} (guard : (CcStep.mk term box (.contradiction trace)).guard ctx = true)
    (facts : CcStepContradictionFacts ctx box trace) :
    ∃ witness, contradictionWitness term box trace = some witness ∧
      Level1.level.Accepts ctx witness (CcStep.mk term box (.contradiction trace)).originalGoal :=
  Proofs.ccstep_contradiction_witness guard facts

theorem ccstep_contradiction_lower {ctx : Context} {input : RuleAppeal}
    {term : Term} {box : Hypbox} {trace : EqTrace.Tree}
    (payload : input.payload = .ccsteps [CcStep.mk term box (.contradiction trace)])
    (guard : input.sourceGuard ctx = true) (facts : CcStepContradictionFacts ctx box trace) :
    ∃ witness, input.lower ctx = some witness ∧ Level1.level.Accepts ctx witness input.conclusion :=
  Proofs.ccstep_contradiction_lower payload guard facts

theorem compatibleFrom_iff (goal : Formula) (steps : List CcStep) :
    compatibleFrom goal steps = true ↔ CompatibleFrom goal steps :=
  Proofs.compatibleFrom_iff goal steps

theorem ccsteps_guard_iff (input : RuleAppeal) (ctx : Context) (first : CcStep) (rest : List CcStep)
    (payload : input.payload = .ccsteps (first :: rest)) :
    input.sourceGuard ctx = true ↔
      input.method = "RW.CCSTEP-LIST-BLDR" ∧ input.conclusion.syntaxOk = true ∧
      first.guard ctx = true ∧ (∀ step ∈ rest, step.guard ctx = true) ∧
      CompatibleFrom first.originalGoal rest ∧
      input.conclusion = (rest.getLast?.getD first).originalGoal ∧
      input.children.map Level1.Appeal.claim = (ccstepPremises first rest).ordered :=
  Proofs.ccsteps_guard_iff input ctx first rest payload

theorem compile_trace_guard_iff (input : RuleAppeal) (ctx : Context) (trace : Trace)
    (payload : input.payload = .compileTrace trace) :
    input.sourceGuard ctx = true ↔
      input.method = "RW.COMPILE-TRACE" ∧ input.conclusion.syntaxOk = true ∧
      trace.guard ctx = true ∧ input.conclusion = trace.formula ∧
      input.children.map Level1.Appeal.claim = keepLast trace.forced :=
  Proofs.compile_trace_guard_iff input ctx trace payload

theorem forced_mem (first : CcStep) (rest : List CcStep) {step : CcStep} {f : Formula}
    (member : step ∈ first :: rest) (forced : f ∈ step.forcedGoals) :
    f ∈ (ccstepPremises first rest).forced :=
  Proofs.forced_mem first rest member forced

theorem lower_spec {input : RuleAppeal} {ctx : Context} {witness : Level1.Appeal}
    (lowered : input.lower ctx = some witness) :
    input.sourceGuard ctx = true ∧ Level1.Appeal.checkForest ctx input.children = true ∧
      Level1.level.Accepts ctx witness input.conclusion :=
  Proofs.lower_spec lowered

/-- The reduction is an executable construction of a checked Level 1 appeal
in the same context. -/
def ruleLevel_refines : ruleLevel.Refines Level1.level :=
  Proofs.refines

theorem ruleLevel_contract : ruleLevel.Contract :=
  ruleLevel_refines.contract Level1.level_contract

theorem source_guard_of_accepts {input : RuleAppeal} {ctx : Context} {f : Formula}
    (accepted : ruleLevel.Accepts ctx input f) : input.sourceGuard ctx = true ∧ f = input.conclusion :=
  Proofs.source_guard_of_accepts accepted

/-- The checked path additionally requires acceptance of the supplied children
and of the generated witness. The source guard alone does not imply success. -/
theorem accepts_iff {input : RuleAppeal} {ctx : Context} {f : Formula} :
    ruleLevel.Accepts ctx input f ↔ f = input.conclusion ∧
      Level1.Appeal.checkForest ctx input.children = true ∧
      ∃ witness, input.candidate ctx = some witness ∧ Level1.level.Accepts ctx witness f :=
  Proofs.accepts_iff

theorem Trace.guard_header {trace : Trace} {ctx : Context} (guard : trace.guard ctx = true) :
    trace.header.atbl ctx = true :=
  Proofs.guard_header guard

theorem Trace.congruence_guard_iff (h : TraceHeader) (kind : Congruence.Kind)
    (children : List Trace) (ctx : Context) :
    (Trace.congruence h kind children).guard ctx = true ↔
      (congruenceStep h kind children).sourceGuard ctx = true ∧
        ∀ child ∈ children, child.guard ctx = true :=
  Proofs.congruence_guard_iff h kind children ctx

theorem Trace.conditionalRule_guard_iff (app : RuleTrace.Application) (children : List Trace)
    (ctx : Context) :
    (Trace.conditionalRule app children).guard ctx = true ↔
      (conditionalRuleStep app children).sourceGuard ctx = true ∧
        ∀ child ∈ children, child.guard ctx = true :=
  Proofs.conditionalRule_guard_iff app children ctx

theorem Trace.conditionalRule_forced (app : RuleTrace.Application) (children : List Trace) :
    (Trace.conditionalRule app children).forced = Trace.forcedList children := rfl

theorem Trace.unconditionalRule_forced (app : RuleTrace.Application) :
    (Trace.unconditionalRule app).forced = [] := rfl

theorem mem_mergeForced (f : Formula) (left right : List Formula) :
    f ∈ mergeForced left right ↔ f ∈ left ∨ f ∈ right :=
  Proofs.mem_mergeForced f left right

/-- The exact ASSUMPTIONS guard and inherited live tables discharge the
primitive inputs including the final reversal of the ordered EqTrace. -/
theorem assumptions_facts_of_guard {ctx : Context} (live : Level6.SourceContext ctx)
    {h : TraceHeader} {extras : EqTrace.Tree} (guard : (Trace.assumptions h extras).guard ctx = true) :
    AssumptionsFacts ctx h extras :=
  Proofs.assumptions_facts_of_guard live guard

theorem assumptions_recipe_of_guard {ctx : Context} {h : TraceHeader} {extras : EqTrace.Tree}
    (guard : (Trace.assumptions h extras).guard ctx = true) :
    ∃ recipe, assumptionsRecipe h extras = some recipe :=
  Proofs.assumptions_recipe_of_guard guard

theorem Trace.ground_guard (h : TraceHeader) (depth : Nat) (ctx : Context) :
    (Trace.ground h depth).guard ctx = (Ground.Step.mk h depth).sourceGuard ctx := by
  rw [Ground.Step.sourceGuard_fields]
  rfl

theorem Trace.ground_forced (h : TraceHeader) (depth : Nat) :
    (Trace.ground h depth).forced = [] := rfl

theorem Trace.compile_accepted {trace : Trace} {ctx : Context} {forced : List Level1.Appeal}
    (guard : trace.guard ctx = true) (arities : TraceArities ctx) (facts : trace.contextFacts ctx)
    (checked : ∀ proof ∈ forced, proof.checkTree ctx = true)
    (available : ∀ f ∈ trace.forced, f ∈ forced.map Level1.Appeal.claim) :
    ∃ proof, trace.compile ctx forced = some proof ∧ Level1.level.Accepts ctx proof trace.formula :=
  Proofs.compile_accepted guard arities facts checked available

theorem compile_trace_lower {ctx : Context} {input : RuleAppeal} {trace : Trace}
    (payload : input.payload = .compileTrace trace) (guard : input.sourceGuard ctx = true)
    (arities : TraceArities ctx) (facts : trace.contextFacts ctx)
    (checked : Level1.Appeal.checkForest ctx input.children = true) :
    ∃ proof, trace.compile ctx input.children = some proof ∧ input.lower ctx = some proof ∧
      Level1.level.Accepts ctx proof input.conclusion :=
  Proofs.compile_trace_lower payload guard arities facts checked

/-- The checked adapter preserves the exact ordered premises and original
goal in the context supplied by its caller. -/
theorem compileCcsteps_spec {ctx : Context} {first : CcStep} {rest : List CcStep}
    {children : List Level1.Appeal} {proof : Level1.Appeal}
    (compiled : compileCcsteps ctx first rest children = some proof) :
    children.map Level1.Appeal.claim = (ccstepPremises first rest).ordered ∧
      Level1.Appeal.checkForest ctx children = true ∧
      Level1.level.Accepts ctx proof (rest.getLast?.getD first).originalGoal :=
  Proofs.compile_ccsteps_spec compiled

/-- Sufficient source guards and facts for an open or obvious rewrite head
followed by a compatible chain of supported rewrites. -/
theorem compileCcsteps_of_guard {ctx : Context} {first : CcStep} {rest : List CcStep}
    {children : List Level1.Appeal}
    (guard : (ccstepsAppeal first rest children).sourceGuard ctx = true)
    (arity : TraceArities ctx) (facts : ∀ step ∈ first :: rest, step.rewriteFacts ctx)
    (checked : Level1.Appeal.checkForest ctx children = true) :
    ∃ proof, compileCcsteps ctx first rest children = some proof ∧
      Level1.level.Accepts ctx proof (rest.getLast?.getD first).originalGoal :=
  Proofs.compile_ccsteps_of_guard guard arity facts checked

/-- A contradiction head takes no residual slot. Its checked EqTrace
witness starts the same ordered fold over the compatible rewrite tail. -/
theorem compileCcsteps_of_contradiction_head {ctx : Context} {term : Term} {box : Hypbox}
    {trace : EqTrace.Tree} {rest : List CcStep} {children : List Level1.Appeal}
    (guard : (ccstepsAppeal ⟨term, box, .contradiction trace⟩ rest children).sourceGuard ctx = true)
    (arity : TraceArities ctx) (facts : CcStepContradictionFacts ctx box trace)
    (restFacts : ∀ step ∈ rest, step.rewriteFacts ctx)
    (checked : Level1.Appeal.checkForest ctx children = true) :
    ∃ proof, compileCcsteps ctx ⟨term, box, .contradiction trace⟩ rest children = some proof ∧
      Level1.level.Accepts ctx proof
        (rest.getLast?.getD ⟨term, box, .contradiction trace⟩).originalGoal :=
  Proofs.compile_ccsteps_of_contradiction_head guard arity facts restFacts checked

theorem ccsteps_ordered_of_guard {ctx : Context} {first : CcStep} {rest : List CcStep}
    {children : List Level1.Appeal}
    (guard : (ccstepsAppeal first rest children).sourceGuard ctx = true) :
    children.map Level1.Appeal.claim = (ccstepPremises first rest).ordered :=
  Proofs.ccsteps_ordered_of_guard guard

/-- Run the ordered rewrite builder directly from its guard and facts. -/
theorem candidateCcsteps_of_guard {ctx : Context} {first : CcStep} {rest : List CcStep}
    {children : List Level1.Appeal}
    (guard : (ccstepsAppeal first rest children).sourceGuard ctx = true)
    (arity : TraceArities ctx) (facts : ∀ step ∈ first :: rest, step.rewriteFacts ctx)
    (checked : Level1.Appeal.checkForest ctx children = true) :
    ∃ proof, (ccstepsAppeal first rest children).candidate ctx = some proof ∧
      Level1.level.Accepts ctx proof (rest.getLast?.getD first).originalGoal :=
  Proofs.candidate_ccsteps_of_guard guard arity facts checked

/-- A contradiction head takes no residual slot. Its checked EqTrace
witness starts the same ordered fold over the compatible rewrite tail. -/
theorem candidateCcsteps_of_contradiction_head {ctx : Context} {term : Term} {box : Hypbox}
    {trace : EqTrace.Tree} {rest : List CcStep} {children : List Level1.Appeal}
    (guard : (ccstepsAppeal ⟨term, box, .contradiction trace⟩ rest children).sourceGuard ctx = true)
    (arity : TraceArities ctx) (facts : CcStepContradictionFacts ctx box trace)
    (restFacts : ∀ step ∈ rest, step.rewriteFacts ctx)
    (checked : Level1.Appeal.checkForest ctx children = true) :
    ∃ proof, (ccstepsAppeal ⟨term, box, .contradiction trace⟩ rest children).candidate ctx = some proof ∧
      Level1.level.Accepts ctx proof
        (rest.getLast?.getD ⟨term, box, .contradiction trace⟩).originalGoal :=
  Proofs.candidate_ccsteps_of_contradiction_head guard arity facts restFacts checked

end Silmaril.Milawa.Level8
