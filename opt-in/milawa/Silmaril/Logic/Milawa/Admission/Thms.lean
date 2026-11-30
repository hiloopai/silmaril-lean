module

public import Silmaril.Logic.Milawa.Admission.Defs
public import Silmaril.Logic.Milawa.Thms
public import Silmaril.Logic.Milawa.Staged.Defs
import Silmaril.Proofs.Logic.Milawa.Admission

public section

namespace Silmaril.Milawa.Admission

/-- A derived formula gives the exact baseline theorem-table transition. -/
theorem Event.verify_of_derivable (prior : State) {statement : Formula}
    (derived : BaselineDerivable prior.context statement) :
    ∃ proof, (Event.verify ⟨"", statement, proof⟩).admit prior = .ok
      { prior with context := { prior.context with
        theorems := insertFormula statement prior.context.theorems } } := by
  obtain ⟨proof, checked, conclusion⟩ := derived
  exact ⟨proof, by simp [Event.admit, Event.admitWith, VerifyEvent.applyWith, checked, conclusion]⟩

/-- A successful admission has checked the ordered obligations in the prepared context. -/
theorem DefineEvent.admitWith_obligations {state next : State} {event : DefineEvent}
    {conclusions : List Formula} {checker : Context → Bool}
    (accepted : event.admitWith state conclusions checker = .ok next) :
    ∃ ready, state.prepare event.name event.formals (.function event.formals event.rawBody) = .ok ready ∧
      conclusions = event.obligations ∧ checker ready.context = true :=
  Proofs.define_admitWith_obligations accepted

theorem DefineEvent.admit_obligations {state next : State} {event : DefineEvent}
    {checker : Context → List Appeal → Bool}
    (accepted : event.admit state checker = .ok next) :
    ∃ ready, state.prepare event.name event.formals (.function event.formals event.rawBody) = .ok ready ∧
      event.appeals.map Appeal.conclusion = event.obligations ∧
      checker ready.context event.appeals = true :=
  Proofs.define_admit_obligations accepted

/-- An ordered list of checked witnesses gives the exact same admitted state. -/
theorem DefineEvent.admitWith_witness {state next : State} {event : DefineEvent}
    {conclusions : List Formula} {checker : Context → Bool}
    (accepted : event.admitWith state conclusions checker = .ok next)
    (witnesses : ∀ ctx, checker ctx = true →
      ∃ proofs, proofs.map Appeal.conclusion = conclusions ∧ Appeal.checkList ctx proofs = true) :
    ∃ proofs, { event with appeals := proofs }.admit state = .ok next :=
  Proofs.define_admitWith_witness accepted witnesses

/-- Baseline derivability of all declared roots recovers the ordered witnesses
in the graph admission's proposed-arity context. -/
theorem DefineEvent.admitWith_derivable {state next : State} {event : DefineEvent}
    {conclusions : List Formula} {checker : Context → Bool}
    (accepted : event.admitWith state conclusions checker = .ok next)
    (derived : ∀ ctx, checker ctx = true → ∀ f ∈ conclusions, BaselineDerivable ctx f) :
    ∃ proofs, { event with appeals := proofs }.admit state = .ok next :=
  admitWith_witness accepted (fun ctx checked => Proofs.ordered_witnesses conclusions (derived ctx checked))

/-- The entire ordered termination list checks in the old theory with the new arity. -/
theorem DefineEvent.obligations_valid {event : DefineEvent} {state next : State}
    {interpret : Interpretation}
    (prior : state.context.Valid interpret)
    (base : state.context.baseEval = true → interpret.BaseCompatible)
    (ordinal : state.context.induction = true → interpret.OrdinalCompatible)
    (accepted : event.admit state = .ok next) :
    ∀ f ∈ event.obligations, f.Valid interpret :=
  Proofs.define_obligations_valid prior base (fun enabled => (ordinal enabled).wellFounded) accepted

/-- A checked event preserves validity in any model of the prior theory and the enabled
rule semantics whose operation or witness realizes the source event's body. -/
theorem Event.admit_valid {event : Event} {state next : State} {interpret : Interpretation}
    (prior : state.context.Valid interpret)
    (base : state.context.baseEval = true → interpret.BaseCompatible)
    (ordinal : state.context.induction = true → interpret.OrdinalCompatible)
    (realized : event.Realizes interpret)
    (accepted : event.admit state = .ok next) : next.context.Valid interpret :=
  Proofs.event_admit_valid prior base (fun enabled => (ordinal enabled).wellFounded) realized accepted

end Silmaril.Milawa.Admission
