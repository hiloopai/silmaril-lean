module

public import Silmaril.Logic.Milawa.FourthSwitch.Defs
import Silmaril.Proofs.Logic.Milawa.FourthSwitch

public section

namespace Silmaril.Milawa.FourthSwitch

theorem graph_derivable {ctx : Context} {proof : Level3.Proof} {formulas : List Formula}
    (accepted : Level5.check ctx proof = some formulas) :
    ∀ f ∈ formulas, BaselineDerivable ctx f :=
  Proofs.graph_derivable accepted

theorem install_authorized {prior : Predecessor} {raw : FirstSwitch.RawCommand}
    {expected : List (String × Admission.DefinitionKey)} {next : Restricted}
    (accepted : prior.install raw expected = .ok next) :
    raw = switchCommand ∧ hasPinnedBodies expected prior.state.history = true ∧
      wrapperGate prior.state.history.context = true ∧
      ThirdSwitch.level5Fidelity ∈ prior.state.history.context.theorems ∧
      (∃ receipt : Fidelity prior.state, prior.fidelity = some receipt) ∧
      next.history = prior.state.history :=
  Proofs.install_authorized accepted

theorem fidelity_derivable {after : ThirdSwitch.Restricted} (receipt : Fidelity after) :
    ∃ before : ThirdSwitch.Restricted,
      BaselineDerivable before.history.context (ThirdSwitch.level5Fidelity) :=
  Proofs.fidelity_derivable receipt

theorem restricted_verify_derivable {state : Restricted} {raw : FirstSwitch.RawCommand}
    {statement : Formula} {proof : Level3.Proof} {next : Admission.State}
    (accepted : state.verify raw statement proof = .ok next) :
    BaselineDerivable state.history.context statement :=
  Proofs.restricted_verify_derivable accepted

theorem verifyFidelity_refines {prior : ThirdSwitch.Restricted} {raw : FirstSwitch.RawCommand}
    {proof : Level3.Proof} {next : Predecessor} (accepted : verifyFidelity prior raw proof = .ok next) :
    prior.verifyLevel5Fidelity raw proof = .ok next.state.history :=
  Proofs.verifyFidelity_refines accepted

theorem restricted_verify_refines {state : Restricted} {raw : FirstSwitch.RawCommand}
    {statement : Formula} {proof : Level3.Proof} {next : Admission.State}
    (accepted : state.verify raw statement proof = .ok next) :
    ∃ appeal, (Admission.Event.verify ⟨"", statement, appeal⟩).admit state.history = .ok next :=
  Proofs.restricted_verify_refines accepted

theorem restricted_define_derivable {state next : Restricted} {event : Admission.DefineEvent}
    {proof : Level3.Proof} (accepted : state.define event proof = .ok next) :
    ∃ ready, state.history.prepare event.name event.formals
      (.function event.formals event.rawBody) = .ok ready ∧
      ∀ f ∈ event.obligations, BaselineDerivable ready.context f :=
  Proofs.restricted_define_derivable accepted

theorem level6_fidelity_derivable {state : Restricted} {raw : FirstSwitch.RawCommand}
    {proof : Level3.Proof} {next : Admission.State}
    (accepted : state.verifyLevel6Fidelity raw proof = .ok next) :
    raw.header = level6FidelityHeader ∧ raw.path = some level6FidelityPath ∧
      BaselineDerivable state.history.context level6Fidelity :=
  Proofs.level6_fidelity_derivable accepted

/-- Native termination checking refines admission of the same definition and
ordered obligations, including the prepared signature and exact successor. -/
theorem restricted_define_refines {state next : Restricted} {event : Admission.DefineEvent}
    {proof : Level3.Proof} (accepted : state.define event proof = .ok next) :
    ∃ appeals, { event with appeals }.admit state.history = .ok next.history :=
  Proofs.restricted_define_refines accepted

theorem level6_fidelity_refines {state : Restricted} {raw : FirstSwitch.RawCommand}
    {proof : Level3.Proof} {next : Admission.State}
    (accepted : state.verifyLevel6Fidelity raw proof = .ok next) :
    state.verify raw level6Fidelity proof = .ok next :=
  Proofs.level6_fidelity_refines accepted

end Silmaril.Milawa.FourthSwitch
