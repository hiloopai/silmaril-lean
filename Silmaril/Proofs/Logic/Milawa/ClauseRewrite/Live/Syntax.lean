module

public import Silmaril.Logic.Milawa.ClauseRewrite.Live.Syntax.Defs

public section

namespace Silmaril.Milawa.ClauseRewrite.Live.Syntax.Proofs

theorem checkRestrictions_passed (defs : List Definition) (depth : Nat)
    (quoted : Substitution) (restrictions : List Term) :
    checkRestrictions defs depth quoted restrictions = some .passed ↔
      ∀ term ∈ restrictions, ∃ value ≠ Object.nil,
        evaluate defs depth (term.substitute (extendGroundingSigma term quoted)) = some (some value) := by
  induction restrictions with
  | nil => simp [checkRestrictions]
  | cons term rest ih =>
    rw [checkRestrictions]
    simp only [List.forall_mem_cons]
    generalize evaluate defs depth (term.substitute (extendGroundingSigma term quoted)) = result
    cases result with
    | none => simp
    | some result =>
      cases result with
      | none => simp
      | some value =>
        by_cases nil : value = Object.nil
        · simp [nil]
        · simp [nil, ih]

end Silmaril.Milawa.ClauseRewrite.Live.Syntax.Proofs
