module

public import Silmaril.Logic.Milawa.SixthSwitch.Defs
import Silmaril.Logic.Milawa.FifthSwitch.Thms

public section

namespace Silmaril.Milawa.SixthSwitch.Proofs

theorem graph_derivable {ctx : Context} {proof : Level7.Proof} {formulas : List Formula}
    (accepted : Level7.check ctx proof = some formulas) :
    ∀ f ∈ formulas, BaselineDerivable ctx f := by
  simp only [Level7.check, bind, Option.bind_eq_some_iff] at accepted
  obtain ⟨_, _, _, _, _, checked, accepted⟩ := accepted
  split at accepted
  · cases accepted
    exact FifthSwitch.graph_derivable checked
  · contradiction

theorem install_authorized {prior : Predecessor} {raw : FirstSwitch.RawCommand}
    {expected : List (String × Admission.DefinitionKey)} {next : Restricted}
    (accepted : prior.install raw expected = .ok next) :
    raw = switchCommand ∧ hasPinnedBodies expected prior.state.history = true ∧
      wrapperGate prior.state.history.context = true ∧
      fidelityFormula ∈ prior.state.history.context.theorems ∧
      (∃ receipt : Fidelity prior.state, prior.fidelity = some receipt) ∧
      next.history = prior.state.history := by
  by_cases record : raw = switchCommand
  · by_cases pins : hasPinnedBodies expected prior.state.history = true
    · by_cases verified : (prior.fidelity.isSome &&
        decide (fidelityFormula ∈ prior.state.history.context.theorems)) = true
      · by_cases gate : wrapperGate prior.state.history.context = true
        · have parts := verified
          simp only [Bool.and_eq_true, decide_eq_true_eq] at parts
          have same : ({ history := prior.state.history } : Restricted) = next := by
            simpa [Predecessor.install, record, pins, verified, gate] using accepted
          cases receiptEq : prior.fidelity with
          | none => simp [receiptEq] at verified
          | some receipt =>
            exact ⟨record, pins, gate, parts.2, ⟨receipt, rfl⟩, congrArg Restricted.history same.symm⟩
        · simp [Predecessor.install, record, pins, verified, gate] at accepted
      · simp [Predecessor.install, record, pins, verified] at accepted
    · simp [Predecessor.install, record, pins] at accepted
  · simp [Predecessor.install, record] at accepted

theorem checked_fidelity_derivable {before : FifthSwitch.Restricted} {raw : FirstSwitch.RawCommand}
    {proof : Level6.Proof} {after : Admission.State} (accepted : checkFidelity before raw proof = .ok after) :
    raw.header = fidelityHeader ∧ raw.path = some fidelityPath ∧
      BaselineDerivable before.history.context fidelityFormula := by
  by_cases exact : raw.header = fidelityHeader ∧ raw.path = some fidelityPath
  · exact ⟨exact.1, exact.2, FifthSwitch.restricted_verify_derivable
      (by simpa [checkFidelity, exact] using accepted)⟩
  · simp [checkFidelity, exact] at accepted

theorem fidelity_derivable {after : FifthSwitch.Restricted} (receipt : Fidelity after) :
    ∃ before : FifthSwitch.Restricted, BaselineDerivable before.history.context fidelityFormula := by
  obtain ⟨before, _, _, checked⟩ := receipt.checked
  exact ⟨before, (checked_fidelity_derivable checked).2.2⟩

theorem restricted_verify_derivable {state : Restricted} {raw : FirstSwitch.RawCommand}
    {statement : Formula} {proof : Level7.Proof} {next : Admission.State}
    (accepted : state.verify raw statement proof = .ok next) :
    BaselineDerivable state.history.context statement := by
  by_cases exact : raw.exactConclusion = true
  · by_cases wellFormed : statement.wellFormed (Admission.arity state.history.context) = true
    · by_cases gate : wrapperGate state.history.context = true
      · by_cases checked : Level7.check state.history.context proof = some [statement]
        · exact graph_derivable checked statement (by simp)
        · simp [Restricted.verify, exact, wellFormed, gate, checked] at accepted
      · simp [Restricted.verify, exact, wellFormed, gate] at accepted
    · simp [Restricted.verify, exact, wellFormed] at accepted
  · simp [Restricted.verify, exact] at accepted

end Silmaril.Milawa.SixthSwitch.Proofs
