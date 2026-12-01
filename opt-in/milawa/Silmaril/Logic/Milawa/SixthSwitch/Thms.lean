module

public import Silmaril.Logic.Milawa.SixthSwitch.Defs
import Silmaril.Proofs.Logic.Milawa.SixthSwitch

public section

namespace Silmaril.Milawa.SixthSwitch

theorem graph_derivable {ctx : Context} {proof : Level7.Proof} {formulas : List Formula}
    (accepted : Level7.check ctx proof = some formulas) :
    ∀ f ∈ formulas, BaselineDerivable ctx f :=
  Proofs.graph_derivable accepted

theorem install_authorized {prior : Predecessor} {raw : FirstSwitch.RawCommand}
    {expected : List (String × Admission.DefinitionKey)} {next : Restricted}
    (accepted : prior.install raw expected = .ok next) :
    raw = switchCommand ∧ hasPinnedBodies expected prior.state.history = true ∧
      wrapperGate prior.state.history.context = true ∧
      fidelityFormula ∈ prior.state.history.context.theorems ∧
      (∃ receipt : Fidelity prior.state, prior.fidelity = some receipt) ∧
      next.history = prior.state.history :=
  Proofs.install_authorized accepted

theorem checked_fidelity_derivable {before : FifthSwitch.Restricted} {raw : FirstSwitch.RawCommand}
    {proof : Level6.Proof} {after : Admission.State} (accepted : checkFidelity before raw proof = .ok after) :
    raw.header = fidelityHeader ∧ raw.path = some fidelityPath ∧
      BaselineDerivable before.history.context fidelityFormula :=
  Proofs.checked_fidelity_derivable accepted

theorem fidelity_derivable {after : FifthSwitch.Restricted} (receipt : Fidelity after) :
    ∃ before : FifthSwitch.Restricted,
      BaselineDerivable before.history.context (fidelityFormula) :=
  Proofs.fidelity_derivable receipt

theorem restricted_verify_derivable {state : Restricted} {raw : FirstSwitch.RawCommand}
    {statement : Formula} {proof : Level7.Proof} {next : Admission.State}
    {recipes : Option Level7.Blocks.Recipes} (accepted : state.verify raw statement proof recipes = .ok next) :
    BaselineDerivable state.history.context statement :=
  Proofs.restricted_verify_derivable accepted

theorem restricted_define_derivable {state next : Restricted} {event : Admission.DefineEvent}
    {proof : Level7.Proof} {recipes : Option Level7.Blocks.Recipes}
    (accepted : state.define event proof recipes = .ok next) :
    ∃ ready, state.history.prepare event.name event.formals (.function event.formals event.rawBody) = .ok ready ∧
      ∀ f ∈ event.obligations, BaselineDerivable ready.context f :=
  Proofs.restricted_define_derivable accepted

end Silmaril.Milawa.SixthSwitch
