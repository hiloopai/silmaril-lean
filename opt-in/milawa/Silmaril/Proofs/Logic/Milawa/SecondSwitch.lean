module

public import Silmaril.Logic.Milawa.SecondSwitch.Defs
import Silmaril.Logic.Milawa.FirstSwitch.Thms
import Silmaril.Logic.Milawa.Level3.Thms

public section

namespace Silmaril.Milawa.SecondSwitch.Proofs

theorem install_authorized {prior : Predecessor} {raw : FirstSwitch.RawCommand} {next : Restricted}
    (installed : prior.install raw = .ok next) :
    raw = switchCommand ∧ prior.state.active = .level2 ∧
      hasPinnedBodies prior.state.history = true ∧ wrapperGate prior.state.history.context = true ∧
      Staged.fidelity candidate ∈ prior.state.history.context.theorems ∧
      (∃ receipt : Fidelity prior.state, prior.fidelity = some receipt) ∧
      next.history = prior.state.history := by
  classical
  by_cases record : raw = switchCommand <;> by_cases active : prior.state.active = .level2 <;>
    by_cases pins : hasPinnedBodies prior.state.history = true <;>
    by_cases gate : wrapperGate prior.state.history.context = true <;>
    by_cases mem : Staged.fidelity candidate ∈ prior.state.history.context.theorems <;>
    cases receiptEq : prior.fidelity <;>
    simp_all [Predecessor.install]
  rename_i receipt
  subst next
  exact ⟨⟨receipt, trivial⟩, rfl⟩

theorem fidelity_derivable {after : FirstSwitch.State} (receipt : Fidelity after) :
    ∃ before : FirstSwitch.State,
      before.active = .level2 ∧ BaselineDerivable before.history.context (Staged.fidelity candidate) := by
  obtain ⟨before, _, _, _, active, checked⟩ := receipt.checked
  exact ⟨before, active, FirstSwitch.dag_verify_derivable checked⟩

theorem restricted_verify_derivable {state : Restricted} {raw : FirstSwitch.RawCommand}
    {statement : Formula} {dag : Level2.Dag} {next : Admission.State}
    (accepted : state.verify raw statement dag = .ok next) :
    BaselineDerivable state.history.context statement := by
  by_cases exact : raw.exactConclusion = true
  · by_cases wellFormed : statement.wellFormed (Admission.arity state.history.context) = true
    · by_cases gate : wrapperGate state.history.context = true
      · by_cases proof : Level3.check state.history.context dag = some [statement]
        · exact Level3.derivable proof statement (by simp)
        · simp [Restricted.verify, exact, wellFormed, gate, proof] at accepted
      · simp [Restricted.verify, exact, wellFormed, gate] at accepted
    · simp [Restricted.verify, exact, wellFormed] at accepted
  · simp [Restricted.verify, exact] at accepted

end Silmaril.Milawa.SecondSwitch.Proofs
