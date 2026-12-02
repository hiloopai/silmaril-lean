module

public import Silmaril.Logic.Milawa.Level8.Defs
import Silmaril.Proofs.Logic.Milawa.Level8

public section

namespace Silmaril.Milawa.Level8

universe u v w

variable {Term : Type u} {Formula : Type v} {Proof : Formula → Type w}

theorem mem_mergeForced (goal : Formula) (left right : List Formula) :
    goal ∈ mergeForced left right ↔ goal ∈ left ∨ goal ∈ right :=
  Proofs.mem_mergeForced goal left right

theorem compatibleFrom_iff [DecidableEq Formula] (clauses : ClauseSyntax Term Formula)
    (goal : Formula) (steps : List (CcStep Term Formula)) :
    compatibleFrom clauses goal steps = true ↔ CompatibleFrom clauses goal steps :=
  Proofs.compatibleFrom_iff clauses goal steps

theorem compatible_tail_has_residual {clauses : ClauseSyntax Term Formula}
    {goal : Formula} {steps : List (CcStep Term Formula)}
    (compatible : CompatibleFrom clauses goal steps) {step : CcStep Term Formula}
    (member : step ∈ steps) : (step.residualGoal clauses).isSome = true :=
  Proofs.compatible_tail_has_residual compatible member

theorem matchesCcSteps_iff [DecidableEq Formula] (clauses : ClauseSyntax Term Formula)
    (steps : CcSteps Term Formula) (conclusion : Formula) (children : List Formula) :
    steps.matchesAppeal clauses conclusion children = true ↔
      CompatibleFrom clauses (steps.first.originalGoal clauses) steps.rest ∧
      conclusion = steps.originalGoal clauses ∧ children = (steps.premises clauses).ordered :=
  Proofs.matchesCcSteps_iff clauses steps conclusion children

theorem reuseResidual_isSome [DecidableEq Formula] (clauses : ClauseSyntax Term Formula)
    (steps : CcSteps Term Formula) (proofs : ProofList Proof (steps.premises clauses).ordered) :
    (steps.reuseResidual clauses proofs).isSome = true ↔
      CompatibleFrom clauses (steps.first.originalGoal clauses) steps.rest ∧
      steps.first.residualGoal clauses = some (steps.originalGoal clauses) :=
  Proofs.reuseResidual_isSome clauses steps proofs

/-- The low builder can recover the full forced-goal sequence from the
high builder's compressed children, without drawing on the residual proof. -/
theorem restoreForced_isSome [DecidableEq Formula] (clauses : ClauseSyntax Term Formula)
    (steps : CcSteps Term Formula) (proofs : ProofList Proof (steps.premises clauses).ordered) :
    (steps.restoreForced clauses proofs).isSome = true :=
  Proofs.restoreForced_isSome clauses steps proofs

theorem matchesCompileTrace_iff [DecidableEq Formula] (traceFormula : Formula)
    (trace : TraceGoals Formula) (conclusion : Formula) (children : List Formula) :
    matchesCompileTraceAppeal traceFormula trace conclusion children = true ↔
      conclusion = traceFormula ∧ children = compileTracePremises trace := by
  simp [matchesCompileTraceAppeal]

theorem restoreTraceForced_isSome [DecidableEq Formula] (trace : TraceGoals Formula)
    (proofs : ProofList Proof (compileTracePremises trace)) :
    (restoreTraceForced trace proofs).isSome = true :=
  Proofs.restoreTraceForced_isSome trace proofs

end Silmaril.Milawa.Level8
