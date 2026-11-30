module

public import Silmaril.Logic.Milawa.FourthSwitch.Defs
import Silmaril.Logic.Milawa.ThirdSwitch.Thms
import Silmaril.Logic.Milawa.Admission.Thms

public section

namespace Silmaril.Milawa.FourthSwitch.Proofs

theorem graph_derivable {ctx : Context} {proof : Level3.Proof} {formulas : List Formula}
    (accepted : Level5.check ctx proof = some formulas) :
    ∀ f ∈ formulas, BaselineDerivable ctx f := by
  simp only [Level5.check, bind, Option.bind_eq_some_iff] at accepted
  obtain ⟨_, _, _, _, _, checked, accepted⟩ := accepted
  split at accepted
  · cases accepted
    exact ThirdSwitch.graph_derivable checked
  · contradiction

theorem install_authorized {prior : Predecessor} {raw : FirstSwitch.RawCommand}
    {expected : List (String × Admission.DefinitionKey)} {next : Restricted}
    (accepted : prior.install raw expected = .ok next) :
    raw = switchCommand ∧ hasPinnedBodies expected prior.state.history = true ∧
      wrapperGate prior.state.history.context = true ∧
      ThirdSwitch.level5Fidelity ∈ prior.state.history.context.theorems ∧
      (∃ receipt : Fidelity prior.state, prior.fidelity = some receipt) ∧
      next.history = prior.state.history := by
  by_cases record : raw = switchCommand
  · by_cases pins : hasPinnedBodies expected prior.state.history = true
    · by_cases verified : (prior.fidelity.isSome &&
        decide (ThirdSwitch.level5Fidelity ∈ prior.state.history.context.theorems)) = true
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

theorem fidelity_derivable {after : ThirdSwitch.Restricted} (receipt : Fidelity after) :
    ∃ before : ThirdSwitch.Restricted,
      BaselineDerivable before.history.context (ThirdSwitch.level5Fidelity) := by
  obtain ⟨before, _, _, checked⟩ := receipt.checked
  exact ⟨before, (ThirdSwitch.level5_fidelity_derivable checked).2.2⟩

theorem restricted_verify_derivable {state : Restricted} {raw : FirstSwitch.RawCommand}
    {statement : Formula} {proof : Level3.Proof} {next : Admission.State}
    (accepted : state.verify raw statement proof = .ok next) :
    BaselineDerivable state.history.context statement := by
  by_cases exact : raw.exactConclusion = true
  · by_cases wellFormed : statement.wellFormed (Admission.arity state.history.context) = true
    · by_cases gate : wrapperGate state.history.context = true
      · by_cases checked : Level5.check state.history.context proof = some [statement]
        · exact graph_derivable checked statement (by simp)
        · simp [Restricted.verify, exact, wellFormed, gate, checked] at accepted
      · simp [Restricted.verify, exact, wellFormed, gate] at accepted
    · simp [Restricted.verify, exact, wellFormed] at accepted
  · simp [Restricted.verify, exact] at accepted

theorem verifyFidelity_refines {prior : ThirdSwitch.Restricted} {raw : FirstSwitch.RawCommand}
    {proof : Level3.Proof} {next : Predecessor} (accepted : verifyFidelity prior raw proof = .ok next) :
    prior.verifyLevel5Fidelity raw proof = .ok next.state.history := by
  unfold verifyFidelity at accepted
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

theorem restricted_define_derivable {state next : Restricted} {event : Admission.DefineEvent}
    {proof : Level3.Proof} (accepted : state.define event proof = .ok next) :
    ∃ ready, state.history.prepare event.name event.formals
      (.function event.formals event.rawBody) = .ok ready ∧
      ∀ f ∈ event.obligations, BaselineDerivable ready.context f := by
  cases declared : proof.dag.claims with
  | none => simp [Restricted.define, declared] at accepted
  | some claims =>
    cases h : event.admitWith state.history claims
        (fun ctx => wrapperGate ctx && Level5.check ctx proof == some claims) with
    | error => simp [Restricted.define, declared, h, bind, Except.bind] at accepted
    | ok after =>
      obtain ⟨ready, prepared, ordered, checked⟩ := Admission.DefineEvent.admitWith_obligations h
      simp only [Bool.and_eq_true, beq_iff_eq] at checked
      exact ⟨ready, prepared, ordered ▸ graph_derivable checked.2⟩

theorem level6_fidelity_derivable {state : Restricted} {raw : FirstSwitch.RawCommand}
    {proof : Level3.Proof} {next : Admission.State}
    (accepted : state.verifyLevel6Fidelity raw proof = .ok next) :
    raw.header = level6FidelityHeader ∧ raw.path = some level6FidelityPath ∧
      BaselineDerivable state.history.context level6Fidelity := by
  by_cases exact : raw.header = level6FidelityHeader ∧ raw.path = some level6FidelityPath
  · exact ⟨exact.1, exact.2, restricted_verify_derivable
      (by simpa [Restricted.verifyLevel6Fidelity, exact] using accepted)⟩
  · simp [Restricted.verifyLevel6Fidelity, exact] at accepted

theorem restricted_define_refines {state next : Restricted} {event : Admission.DefineEvent}
    {proof : Level3.Proof} (accepted : state.define event proof = .ok next) :
    ∃ appeals, { event with appeals }.admit state.history = .ok next.history := by
  cases declared : proof.dag.claims with
  | none => simp [Restricted.define, declared] at accepted
  | some claims =>
    cases admitted : event.admitWith state.history claims
        (fun ctx => wrapperGate ctx && Level5.check ctx proof == some claims) with
    | error => simp [Restricted.define, declared, admitted, bind, Except.bind] at accepted
    | ok history =>
      have same : ({ history } : Restricted) = next := by
        simpa [Restricted.define, declared, admitted, bind, Except.bind, pure, Except.pure] using accepted
      subst next
      apply Admission.DefineEvent.admitWith_derivable admitted
      intro ctx checked
      simp only [Bool.and_eq_true, beq_iff_eq] at checked
      exact graph_derivable checked.2

theorem level6_fidelity_refines {state : Restricted} {raw : FirstSwitch.RawCommand}
    {proof : Level3.Proof} {next : Admission.State}
    (accepted : state.verifyLevel6Fidelity raw proof = .ok next) :
    state.verify raw level6Fidelity proof = .ok next := by
  obtain ⟨header, path, _⟩ := level6_fidelity_derivable accepted
  simpa [Restricted.verifyLevel6Fidelity, header, path] using accepted

end Silmaril.Milawa.FourthSwitch.Proofs
