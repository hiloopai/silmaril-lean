module

public import Silmaril.Logic.Milawa.SecondSwitch.Defs
import Silmaril.Proofs.Logic.Milawa.SecondSwitch

public section

namespace Silmaril.Milawa.SecondSwitch

/-- Installation keeps the predecessor's admitted theory and requires exact source pins
and a fidelity VERIFY checked while Level 2 was active. -/
theorem install_authorized {prior : Predecessor} {raw : FirstSwitch.RawCommand} {next : Restricted}
    (installed : prior.install raw = .ok next) :
    raw = switchCommand ∧ prior.state.active = .level2 ∧
      hasPinnedBodies prior.state.history = true ∧ wrapperGate prior.state.history.context = true ∧
      Staged.fidelity candidate ∈ prior.state.history.context.theorems ∧
      (∃ receipt : Fidelity prior.state, prior.fidelity = some receipt) ∧
      next.history = prior.state.history :=
  Proofs.install_authorized installed

theorem fidelity_derivable {after : FirstSwitch.State} (receipt : Fidelity after) :
    ∃ before : FirstSwitch.State,
      before.active = .level2 ∧ BaselineDerivable before.history.context (Staged.fidelity candidate) :=
  Proofs.fidelity_derivable receipt

theorem restricted_verify_derivable {state : Restricted} {raw : FirstSwitch.RawCommand}
    {statement : Formula} {dag : Level3.Proof} {next : Admission.State}
    (accepted : state.verify raw statement dag = .ok next) :
    BaselineDerivable state.history.context statement :=
  Proofs.restricted_verify_derivable accepted

/-- The fidelity receipt and admitted state come from one graph VERIFY in the live context. -/
theorem verifyFidelity_refines {prior : FirstSwitch.State} {raw : FirstSwitch.RawCommand}
    {dag : Level2.Dag} {next : Predecessor} (accepted : verifyFidelity prior raw dag = .ok next) :
    prior.admitDagVerify raw (Staged.fidelity candidate) dag = .ok next.state :=
  Proofs.verifyFidelity_refines accepted

/-- A restricted native VERIFY gives the exact baseline successor history. -/
theorem restricted_verify_refines {state : Restricted} {raw : FirstSwitch.RawCommand}
    {statement : Formula} {dag : Level3.Proof} {next : Admission.State}
    (accepted : state.verify raw statement dag = .ok next) :
    ∃ proof, (Admission.Event.verify ⟨"", statement, proof⟩).admit state.history = .ok next :=
  Proofs.restricted_verify_refines accepted

theorem restricted_define_derivable {state next : Restricted} {event : Admission.DefineEvent}
    {proof : Level3.Proof} (accepted : state.define event proof = .ok next) :
    ∃ ready, state.history.prepare event.name event.formals
      (.function event.formals event.rawBody) = .ok ready ∧
      ∀ f ∈ event.obligations, BaselineDerivable ready.context f :=
  Proofs.restricted_define_derivable accepted

/-- Graph DEFINE and baseline DEFINE produce exactly the same admitted history. -/
theorem restricted_define_refines {state next : Restricted} {event : Admission.DefineEvent}
    {proof : Level3.Proof} (accepted : state.define event proof = .ok next) :
    ∃ appeals, { event with appeals }.admit state.history = .ok next.history :=
  Proofs.restricted_define_refines accepted

end Silmaril.Milawa.SecondSwitch
