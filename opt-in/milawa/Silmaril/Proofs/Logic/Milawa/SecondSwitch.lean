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
  classical
  by_cases record : raw = switchCommand
  swap
  · simp [Predecessor.install, record] at installed
  by_cases active : prior.state.active = .level2
  swap
  · simp [Predecessor.install, record, active] at installed
  by_cases pins : hasPinnedBodies prior.state.history = true
  swap
  · simp [Predecessor.install, record, active, pins] at installed
  cases receiptEq : prior.fidelity with
  | none => simp [Predecessor.install, record, active, pins, receiptEq] at installed
  | some receipt =>
    by_cases mem : Staged.fidelity candidate ∈ prior.state.history.context.theorems
    swap
    · simp [Predecessor.install, record, active, pins, receiptEq, mem] at installed
    by_cases gate : wrapperGate prior.state.history.context = true
    swap
    · simp [Predecessor.install, record, active, pins, receiptEq, mem, gate] at installed
    simp [Predecessor.install, record, active, pins, receiptEq, mem, gate] at installed
    subst next
    exact ⟨record, active, pins, gate, mem, ⟨receipt, rfl⟩, rfl⟩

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

theorem verifyFidelity_refines {prior : FirstSwitch.State} {raw : FirstSwitch.RawCommand}
    {dag : Level2.Dag} {next : Predecessor} (accepted : verifyFidelity prior raw dag = .ok next) :
    prior.admitDagVerify raw (Staged.fidelity candidate) dag = .ok next.state := by
  unfold verifyFidelity at accepted
  split at accepted <;> try contradiction
  split at accepted <;> try contradiction
  split at accepted <;> try contradiction
  rename_i checked
  cases accepted
  exact checked

theorem restricted_verify_refines {state : Restricted} {raw : FirstSwitch.RawCommand}
    {statement : Formula} {dag : Level3.Proof} {next : Admission.State}
    (accepted : state.verify raw statement dag = .ok next) :
    ∃ proof, (Admission.Event.verify ⟨"", statement, proof⟩).admit state.history = .ok next := by
  have derived := restricted_verify_derivable accepted
  simp only [Restricted.verify] at accepted
  split at accepted <;> try contradiction
  split at accepted <;> try contradiction
  split at accepted <;> try contradiction
  split at accepted <;> try contradiction
  cases accepted
  exact Admission.Event.verify_of_derivable state.history derived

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

theorem restricted_define_refines {state next : Restricted} {event : Admission.DefineEvent}
    {proof : Level3.Proof} (accepted : state.define event proof = .ok next) :
    ∃ appeals, { event with appeals }.admit state.history = .ok next.history := by
  cases declared : proof.dag.claims with
  | none => simp [Restricted.define, declared] at accepted
  | some claims =>
    cases admitted : event.admitWith state.history claims
        (fun ctx => wrapperGate ctx && Level3.check ctx proof == some claims) with
    | error => simp [Restricted.define, declared, admitted, bind, Except.bind] at accepted
    | ok history =>
      have same : ({ history } : Restricted) = next := by
        simpa [Restricted.define, declared, admitted, bind, Except.bind, pure, Except.pure] using accepted
      subst next
      apply Admission.DefineEvent.admitWith_derivable admitted
      intro ctx checked
      simp only [Bool.and_eq_true, beq_iff_eq] at checked
      exact Level3.derivable checked.2

end Silmaril.Milawa.SecondSwitch.Proofs
