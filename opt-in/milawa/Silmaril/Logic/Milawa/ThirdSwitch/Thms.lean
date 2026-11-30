module

public import Silmaril.Logic.Milawa.ThirdSwitch.Defs
import Silmaril.Proofs.Logic.Milawa.ThirdSwitch

public section

namespace Silmaril.Milawa.ThirdSwitch

theorem graph_derivable {ctx : Context} {proof : Level3.Proof} {formulas : List Formula}
    (accepted : Level4.check ctx proof = some formulas) :
    ∀ f ∈ formulas, BaselineDerivable ctx f :=
  Proofs.graph_derivable accepted

theorem install_authorized {prior : Predecessor} {raw : FirstSwitch.RawCommand}
    {expected : List (String × Admission.DefinitionKey)} {next : Restricted}
    (accepted : prior.install raw expected = .ok next) :
    raw = switchCommand ∧ hasPinnedBodies expected prior.state.history = true ∧
      Level4.wrapperGate prior.state.history.context = true ∧
      Staged.fidelity candidate ∈ prior.state.history.context.theorems ∧
      (∃ receipt : Fidelity prior.state, prior.fidelity = some receipt) ∧
      next.history = prior.state.history :=
  Proofs.install_authorized accepted

theorem fidelity_derivable {after : SecondSwitch.Restricted} (receipt : Fidelity after) :
    ∃ before : SecondSwitch.Restricted,
      BaselineDerivable before.history.context (Staged.fidelity candidate) :=
  Proofs.fidelity_derivable receipt

theorem restricted_verify_derivable {state : Restricted} {raw : FirstSwitch.RawCommand}
    {statement : Formula} {proof : Level3.Proof} {next : Admission.State}
    (accepted : state.verify raw statement proof = .ok next) :
    BaselineDerivable state.history.context statement :=
  Proofs.restricted_verify_derivable accepted

/-- The fidelity receipt records the same history as the active Level 3 VERIFY. -/
theorem verifyFidelity_refines {prior : SecondSwitch.Restricted} {raw : FirstSwitch.RawCommand}
    {proof : Level3.Proof} {next : Predecessor} (accepted : verifyFidelity prior raw proof = .ok next) :
    prior.verify raw (Staged.fidelity candidate) proof = .ok next.state.history :=
  Proofs.verifyFidelity_refines accepted

/-- The restricted Level 4 VERIFY has the exact baseline transition. -/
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

theorem level5_fidelity_derivable {state : Restricted} {raw : FirstSwitch.RawCommand}
    {proof : Level3.Proof} {next : Admission.State}
    (accepted : state.verifyLevel5Fidelity raw proof = .ok next) :
    raw.header = level5FidelityHeader ∧ raw.path = some level5FidelityPath ∧
      BaselineDerivable state.history.context level5Fidelity :=
  Proofs.level5_fidelity_derivable accepted

/-- The Level 4 graph definition has the exact baseline transition. -/
theorem restricted_define_refines {state next : Restricted} {event : Admission.DefineEvent}
    {proof : Level3.Proof} (accepted : state.define event proof = .ok next) :
    ∃ appeals, { event with appeals }.admit state.history = .ok next.history :=
  Proofs.restricted_define_refines accepted

theorem level5_fidelity_refines {state : Restricted} {raw : FirstSwitch.RawCommand}
    {proof : Level3.Proof} {next : Admission.State}
    (accepted : state.verifyLevel5Fidelity raw proof = .ok next) :
    state.verify raw level5Fidelity proof = .ok next := by
  obtain ⟨header, path, _⟩ := level5_fidelity_derivable accepted
  simpa [Restricted.verifyLevel5Fidelity, header, path] using accepted

end Silmaril.Milawa.ThirdSwitch
