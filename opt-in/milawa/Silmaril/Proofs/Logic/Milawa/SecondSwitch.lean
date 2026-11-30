module

public import Silmaril.Logic.Milawa.SecondSwitch.Defs
import Silmaril.Logic.Milawa.FirstSwitch.Thms
import Silmaril.Logic.Milawa.Admission.Thms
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
  by_cases record : raw = switchCommand
  · by_cases active : prior.state.active = .level2
    · by_cases pins : hasPinnedBodies prior.state.history = true
      · by_cases verified : (prior.fidelity.isSome &&
          decide (Staged.fidelity candidate ∈ prior.state.history.context.theorems)) = true
        · by_cases gate : wrapperGate prior.state.history.context = true
          · have verifiedParts := verified
            simp only [Bool.and_eq_true, decide_eq_true_eq] at verifiedParts
            have mem := verifiedParts.2
            have same : ({ history := prior.state.history } : Restricted) = next := by
              simpa [Predecessor.install, record, active, pins, verified, gate] using installed
            cases receiptEq : prior.fidelity with
            | none => simp [receiptEq] at verified
            | some receipt =>
              exact ⟨record, active, pins, gate, mem, ⟨receipt, rfl⟩, congrArg Restricted.history same.symm⟩
          · simp [Predecessor.install, record, active, pins, verified, gate] at installed
        · simp [Predecessor.install, record, active, pins, verified] at installed
      · simp [Predecessor.install, record, active, pins] at installed
    · simp [Predecessor.install, record, active] at installed
  · simp [Predecessor.install, record] at installed

theorem fidelity_derivable {after : FirstSwitch.State} (receipt : Fidelity after) :
    ∃ before : FirstSwitch.State,
      before.active = .level2 ∧ BaselineDerivable before.history.context (Staged.fidelity candidate) := by
  obtain ⟨before, _, _, _, active, checked⟩ := receipt.checked
  exact ⟨before, active, FirstSwitch.dag_verify_derivable checked⟩

theorem restricted_verify_derivable {state : Restricted} {raw : FirstSwitch.RawCommand}
    {statement : Formula} {dag : Level3.Proof} {next : Admission.State}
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

theorem restricted_define_derivable {state next : Restricted} {event : Admission.DefineEvent}
    {proof : Level3.Proof} (accepted : state.define event proof = .ok next) :
    ∃ ready, state.history.prepare event.name event.formals
      (.function event.formals event.rawBody) = .ok ready ∧
      ∀ f ∈ event.obligations, BaselineDerivable ready.context f := by
  cases declared : proof.dag.claims with
  | none => simp [Restricted.define, declared] at accepted
  | some claims =>
    cases h : event.admitWith state.history claims
        (fun ctx => wrapperGate ctx && Level3.check ctx proof == some claims) with
    | error => simp [Restricted.define, declared, h, bind, Except.bind] at accepted
    | ok after =>
      obtain ⟨ready, prepared, ordered, checked⟩ := Admission.DefineEvent.admitWith_obligations h
      simp only [Bool.and_eq_true, beq_iff_eq] at checked
      exact ⟨ready, prepared, ordered ▸ Level3.derivable checked.2⟩

end Silmaril.Milawa.SecondSwitch.Proofs
