module

public import Silmaril.Logic.Milawa.FifthSwitch.Defs
import Silmaril.Proofs.Logic.Milawa.FifthSwitch

public section

namespace Silmaril.Milawa.FifthSwitch

theorem graph_derivable {ctx : Context} {proof : Level6.Proof} {formulas : List Formula}
    (accepted : Level6.check ctx proof = some formulas) :
    ∀ f ∈ formulas, BaselineDerivable ctx f :=
  Proofs.graph_derivable accepted

theorem install_authorized {prior : Predecessor} {raw : FirstSwitch.RawCommand}
    {expected : List (String × Admission.DefinitionKey)} {next : Restricted}
    (accepted : prior.install raw expected = .ok next) :
    raw = switchCommand ∧ hasPinnedBodies expected prior.state.history = true ∧
      wrapperGate prior.state.history.context = true ∧
      FourthSwitch.level6Fidelity ∈ prior.state.history.context.theorems ∧
      (∃ receipt : Fidelity prior.state, prior.fidelity = some receipt) ∧
      next.history = prior.state.history :=
  Proofs.install_authorized accepted

theorem fidelity_derivable {after : FourthSwitch.Restricted} (receipt : Fidelity after) :
    ∃ before : FourthSwitch.Restricted,
      BaselineDerivable before.history.context (FourthSwitch.level6Fidelity) :=
  Proofs.fidelity_derivable receipt

theorem restricted_verify_derivable {state : Restricted} {raw : FirstSwitch.RawCommand}
    {statement : Formula} {proof : Level6.Proof} {next : Admission.State}
    (accepted : state.verify raw statement proof = .ok next) :
    BaselineDerivable state.history.context statement :=
  Proofs.restricted_verify_derivable accepted

theorem restricted_define_derivable {state next : Restricted} {event : Admission.DefineEvent}
    {proof : Level6.Proof} (accepted : state.define event proof = .ok next) :
    ∃ ready, state.history.prepare event.name event.formals
      (.function event.formals event.rawBody) = .ok ready ∧
      ∀ f ∈ event.obligations, BaselineDerivable ready.context f :=
  Proofs.restricted_define_derivable accepted

end Silmaril.Milawa.FifthSwitch
