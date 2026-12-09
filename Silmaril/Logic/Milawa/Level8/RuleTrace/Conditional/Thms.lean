module

public import Silmaril.Logic.Milawa.Level8.RuleTrace.Conditional.Defs
public import Silmaril.Logic.Milawa.Level8.RuleTrace.Thms
import Silmaril.Proofs.Logic.Milawa.Level8.RuleTrace.Conditional

public section

namespace Silmaril.Milawa.Level8.RuleTrace

theorem ConditionalStep.headers_match_iff (step : ConditionalStep) :
    step.children = step.expectedChildren ↔
      step.children.map TraceHeader.lhs = step.app.hypotheses ∧
        ∀ child ∈ step.children, child.box = step.app.target.box ∧ child.iffp = true ∧ child.rhs = truthTerm :=
  ConditionalProofs.headers_match_iff step

theorem ConditionalStep.sourceGuard_iff (step : ConditionalStep) (ctx : Context) :
    step.sourceGuard ctx = true ↔ step.app.sourceGuard ctx = true ∧
      step.children = step.expectedChildren ∧ ∀ child ∈ step.children, child.atbl ctx = true := by
  simp [ConditionalStep.sourceGuard, List.all_eq_true, Bool.and_eq_true, and_assoc]

theorem ConditionalStep.outputGuard_iff (step : ConditionalStep) (ctx : Context) :
    step.outputGuard ctx = true ↔ step.app.OutputFacts ctx ∧ step.HypothesisFacts ctx := by
  cases h : step.app.hypotheses <;>
    simp [ConditionalStep.outputGuard, ConditionalStep.HypothesisFacts, step.app.outputGuard_iff,
      h, Bool.and_eq_true, and_assoc]

theorem ConditionalStep.childrenGuard_iff (step : ConditionalStep) (ctx : Context)
    (proofs : List Level1.Appeal) : step.childrenGuard ctx proofs = true ↔ step.OrderedChildren ctx proofs := by
  simp [ConditionalStep.childrenGuard, ConditionalStep.OrderedChildren, Bool.and_eq_true]

/-- The ordered IFF-to-T children discharge the instantiated rule's
hypotheses under the unmodified parent hypbox. -/
theorem ConditionalStep.reconstruct_accepted {ctx : Context} {step : ConditionalStep} {proofs : List Level1.Appeal}
    (guard : step.sourceGuard ctx = true) (facts : step.HypothesisFacts ctx)
    (children : step.OrderedChildren ctx proofs) :
    ∃ proof, step.reconstruct proofs = some proof ∧
      Level1.level.Accepts ctx proof (under step.app.target.box.formula step.app.nonNilClaim) :=
  ConditionalProofs.reconstruct_accepted guard facts children

theorem ConditionalStep.compile_accepted {ctx : Context} {step : ConditionalStep} {proofs : List Level1.Appeal}
    (guard : step.sourceGuard ctx = true) (facts : step.HypothesisFacts ctx)
    (output : step.app.OutputFacts ctx) (children : step.OrderedChildren ctx proofs) :
    ∃ proof, step.compile proofs = some proof ∧ Level1.level.Accepts ctx proof step.app.target.formula :=
  ConditionalProofs.compile_accepted guard facts output children

end Silmaril.Milawa.Level8.RuleTrace
