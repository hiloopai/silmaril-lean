module

public import Silmaril.Logic.Milawa.ThirdSwitch.Defs
import Silmaril.Logic.Milawa.SecondSwitch.Thms
import Silmaril.Logic.Milawa.Level3.Thms
import Silmaril.Logic.Milawa.Admission.Thms

public section

namespace Silmaril.Milawa.ThirdSwitch.Proofs

theorem graph_derivable {ctx : Context} {proof : Level3.Proof} {formulas : List Formula}
    (accepted : Level4.check ctx proof = some formulas) :
    ∀ f ∈ formulas, BaselineDerivable ctx f := by
  simp only [Level4.check, bind, Option.bind_eq_some_iff] at accepted
  obtain ⟨_, _, _, _, _, checked, accepted⟩ := accepted
  split at accepted
  · cases accepted
    exact Level3.derivable checked
  · contradiction

theorem install_authorized {prior : Predecessor} {raw : FirstSwitch.RawCommand}
    {expected : List (String × Admission.DefinitionKey)} {next : Restricted}
    (accepted : prior.install raw expected = .ok next) :
    raw = switchCommand ∧ hasPinnedBodies expected prior.state.history = true ∧
      Level4.wrapperGate prior.state.history.context = true ∧
      Staged.fidelity candidate ∈ prior.state.history.context.theorems ∧
      (∃ receipt : Fidelity prior.state, prior.fidelity = some receipt) ∧
      next.history = prior.state.history := by
  by_cases record : raw = switchCommand
  · by_cases pins : hasPinnedBodies expected prior.state.history = true
    · by_cases verified : (prior.fidelity.isSome &&
        decide (Staged.fidelity candidate ∈ prior.state.history.context.theorems)) = true
      · by_cases gate : Level4.wrapperGate prior.state.history.context = true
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

theorem fidelity_derivable {after : SecondSwitch.Restricted} (receipt : Fidelity after) :
    ∃ before : SecondSwitch.Restricted,
      BaselineDerivable before.history.context (Staged.fidelity candidate) := by
  obtain ⟨before, _, _, _, checked⟩ := receipt.checked
  exact ⟨before, SecondSwitch.restricted_verify_derivable checked⟩

theorem restricted_verify_derivable {state : Restricted} {raw : FirstSwitch.RawCommand}
    {statement : Formula} {proof : Level3.Proof} {next : Admission.State}
    (accepted : state.verify raw statement proof = .ok next) :
    BaselineDerivable state.history.context statement := by
  by_cases exact : raw.exactConclusion = true
  · by_cases wellFormed : statement.wellFormed (Admission.arity state.history.context) = true
    · by_cases gate : Level4.wrapperGate state.history.context = true
      · by_cases checked : Level4.check state.history.context proof = some [statement]
        · exact graph_derivable checked statement (by simp)
        · simp [Restricted.verify, exact, wellFormed, gate, checked] at accepted
      · simp [Restricted.verify, exact, wellFormed, gate] at accepted
    · simp [Restricted.verify, exact, wellFormed] at accepted
  · simp [Restricted.verify, exact] at accepted

theorem verifyFidelity_refines {prior : SecondSwitch.Restricted} {raw : FirstSwitch.RawCommand}
    {proof : Level3.Proof} {next : Predecessor} (accepted : verifyFidelity prior raw proof = .ok next) :
    prior.verify raw (Staged.fidelity candidate) proof = .ok next.state.history := by
  unfold verifyFidelity at accepted
  split at accepted <;> try contradiction
  split at accepted <;> try contradiction
  rename_i checked
  cases accepted
  exact checked

theorem restricted_verify_refines {state : Restricted} {raw : FirstSwitch.RawCommand}
    {statement : Formula} {proof : Level3.Proof} {next : Admission.State}
    (accepted : state.verify raw statement proof = .ok next) :
    ∃ appeal, (Admission.Event.verify ⟨"", statement, appeal⟩).admit state.history = .ok next := by
  have derived := restricted_verify_derivable accepted
  simp only [Restricted.verify] at accepted
  split at accepted <;> try contradiction
  split at accepted <;> try contradiction
  split at accepted <;> try contradiction
  split at accepted <;> try contradiction
  cases accepted
  exact Admission.Event.verify_of_derivable state.history derived

end Silmaril.Milawa.ThirdSwitch.Proofs
