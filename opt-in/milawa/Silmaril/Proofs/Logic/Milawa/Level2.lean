module

public import Silmaril.Logic.Milawa.Level2.Defs
public import Silmaril.Logic.Milawa.Staged.Defs

public section

namespace Silmaril.Milawa.Level2.Proofs

theorem witness_spec {ctx : Context} {appeal proof : Appeal}
    (produced : witness ctx appeal = some proof) :
    check ctx appeal = true ∧ proof.conclusion = appeal.conclusion ∧ proof.check ctx = true := by
  cases checked : check ctx appeal <;> simp [witness, checked] at produced
  case true =>
    cases expanded : expand ctx appeal <;> simp [expanded] at produced
    case some result =>
      obtain ⟨⟨same, baseline⟩, rfl⟩ := produced
      exact ⟨rfl, same, baseline⟩

theorem checked_derivable {ctx : Context} {appeal : Appeal}
    (accepted : checked ctx appeal = true) : BaselineDerivable ctx appeal.conclusion := by
  cases h : witness ctx appeal with
  | none => simp [checked, h] at accepted
  | some proof =>
    have spec := witness_spec h
    exact ⟨proof, spec.2.2, spec.2.1⟩

private theorem noRule_for_baseline {ctx : Context} {method : Method} {result : Formula}
    {premises : List Formula} {extras : Option Substitution}
    (accepted : checkStep ctx method result premises extras = true) : ruleFor method = none := by
  cases method <;> try rfl
  case commuteOr => simp [checkStep, checkStepWithArity] at accepted
  case unsupported => simp [checkStep, checkStepWithArity] at accepted

mutual
  theorem baseline_preserved {ctx : Context} (appeal : Appeal)
      (accepted : appeal.check ctx = true) :
      check ctx appeal = true ∧ expand ctx appeal = some appeal := by
    cases appeal with
    | node method result premises extras =>
      simp only [Appeal.check_node, Bool.and_eq_true] at accepted
      obtain ⟨head, children⟩ := accepted
      have fallback := noRule_for_baseline head
      obtain ⟨checked, expanded⟩ := baselineList_preserved premises children
      constructor
      · simpa [check, checkRule, fallback, checked] using head
      · simp [expand, expanded, fallback]

  theorem baselineList_preserved {ctx : Context} (premises : List Appeal)
      (accepted : Appeal.checkList ctx premises = true) :
      checkList ctx premises = true ∧ expandList ctx premises = some premises := by
    cases premises with
    | nil => exact ⟨rfl, rfl⟩
    | cons first rest =>
      simp only [Appeal.checkList_cons, Bool.and_eq_true] at accepted
      obtain ⟨firstCheck, firstExpand⟩ := baseline_preserved first accepted.1
      obtain ⟨restCheck, restExpand⟩ := baselineList_preserved rest accepted.2
      constructor
      · simp [checkList, firstCheck, restCheck]
      · simp [expandList, firstExpand, restExpand]
end

theorem witness_of_baseline {ctx : Context} {appeal : Appeal}
    (accepted : appeal.check ctx = true) : witness ctx appeal = some appeal := by
  obtain ⟨checkAccepted, expandAccepted⟩ := baseline_preserved appeal accepted
  simp [witness, checkAccepted, expandAccepted, accepted]

end Silmaril.Milawa.Level2.Proofs
