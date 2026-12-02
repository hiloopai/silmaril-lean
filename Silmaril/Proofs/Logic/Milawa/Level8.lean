module

public import Silmaril.Logic.Milawa.Level8.Defs
public import Silmaril.Logic.Milawa.RulePremises.Thms

public section

namespace Silmaril.Milawa.Level8.Proofs

universe u v w

variable {Term : Type u} {Formula : Type v} {Proof : Formula → Type w}

theorem mem_mergeForced (goal : Formula) (left right : List Formula) :
    goal ∈ mergeForced left right ↔ goal ∈ left ∨ goal ∈ right := by
  cases left <;> cases right <;> simp [mergeForced, or_assoc, or_left_comm]

theorem compatibleFrom_iff [DecidableEq Formula] (clauses : ClauseSyntax Term Formula)
    (goal : Formula) (steps : List (CcStep Term Formula)) :
    compatibleFrom clauses goal steps = true ↔ CompatibleFrom clauses goal steps := by
  induction steps generalizing goal with
  | nil => exact ⟨fun _ => .nil _, fun _ => rfl⟩
  | cons step rest ih =>
    simp only [compatibleFrom, Bool.and_eq_true, decide_eq_true_eq, ih]
    exact ⟨fun ⟨h, t⟩ => .cons h t, fun h => by cases h with | cons h t => exact ⟨h, t⟩⟩

theorem compatible_tail_has_residual {clauses : ClauseSyntax Term Formula}
    {goal : Formula} {steps : List (CcStep Term Formula)}
    (compatible : CompatibleFrom clauses goal steps) {step : CcStep Term Formula}
    (member : step ∈ steps) : (step.residualGoal clauses).isSome = true := by
  induction compatible with
  | nil => simp at member
  | cons edge _ ih =>
    rcases List.mem_cons.mp member with rfl | later
    · simp [edge]
    · exact ih later

theorem matchesCcSteps_iff [DecidableEq Formula] (clauses : ClauseSyntax Term Formula)
    (steps : CcSteps Term Formula) (conclusion : Formula) (children : List Formula) :
    steps.matchesAppeal clauses conclusion children = true ↔
      CompatibleFrom clauses (steps.first.originalGoal clauses) steps.rest ∧
      conclusion = steps.originalGoal clauses ∧ children = (steps.premises clauses).ordered := by
  simp [CcSteps.matchesAppeal, compatibleFrom_iff]

theorem reuseResidual_isSome [DecidableEq Formula] (clauses : ClauseSyntax Term Formula)
    (steps : CcSteps Term Formula) (proofs : ProofList Proof (steps.premises clauses).ordered) :
    (steps.reuseResidual clauses proofs).isSome = true ↔
      CompatibleFrom clauses (steps.first.originalGoal clauses) steps.rest ∧
      steps.first.residualGoal clauses = some (steps.originalGoal clauses) := by
  by_cases h : compatibleFrom clauses (steps.first.originalGoal clauses) steps.rest = true
  · have compatible := (compatibleFrom_iff _ _ _).mp h
    simpa [CcSteps.reuseResidual, h, compatible, CcSteps.premises] using
      (steps.premises clauses).reuseResidual_isSome (steps.originalGoal clauses) proofs
  · have incompatible : ¬ CompatibleFrom clauses (steps.first.originalGoal clauses) steps.rest :=
      fun compatible => h ((compatibleFrom_iff _ _ _).mpr compatible)
    simp [CcSteps.reuseResidual, h, incompatible]

theorem restoreForced_isSome [DecidableEq Formula] (clauses : ClauseSyntax Term Formula)
    (steps : CcSteps Term Formula) (proofs : ProofList Proof (steps.premises clauses).ordered) :
    (steps.restoreForced clauses proofs).isSome = true := by
  apply (ProofList.select_isSome _ _).mpr
  intro goal member
  exact (mem_keepLast goal _).mpr member

theorem restoreTraceForced_isSome [DecidableEq Formula] (trace : TraceGoals Formula)
    (proofs : ProofList Proof (compileTracePremises trace)) :
    (restoreTraceForced trace proofs).isSome = true := by
  apply (ProofList.select_isSome _ _).mpr
  intro goal member
  exact (mem_keepLast goal _).mpr member

end Silmaril.Milawa.Level8.Proofs
