module

public import Silmaril.Logic.Milawa.Admission.Skolem.Defs
import Silmaril.Proofs.Logic.Milawa.Admission.Skolem
import Silmaril.Proofs.Logic.Milawa.Admission.Extension

public section

namespace Silmaril.Milawa.Admission.SkolemEvent

/-- Every well-formed formula of the old language keeps its truth at every valuation. -/
theorem extend_preserves_prior_language (event : SkolemEvent) (state : State)
    (prior : Interpretation) (env : Valuation) (formula : Formula)
    (unbound : state.context.arities.lookup event.name = none)
    (formed : formula.wellFormed (arity state.context) = true) :
    formula.holds (event.extend prior) env ↔ formula.holds prior env :=
  Proofs.holds_agrees
    (fun target different args => Proofs.assign_signature_agrees event.name event.formals.length
      (event.chooseWitness prior) prior target args (.inl different)) env formula
    (Proofs.formula_absent (fun count => by simp [arity, unbound]) formula formed)

/-- The actual SKOLEM admission has a conservative model with a classical witness. -/
theorem admit_conservative {event : SkolemEvent} {state next : State} {prior : Interpretation}
    (model : state.ValidModel prior) (fresh : event.freshSignature state = true)
    (accepted : event.admit state = .ok next) : event.Conservative state next prior :=
  Proofs.skolem_conservative model fresh accepted

theorem admit_hasModel {event : SkolemEvent} {state next : State}
    (model : state.HasModel) (fresh : event.freshSignature state = true)
    (accepted : event.admit state = .ok next) : next.HasModel := by
  obtain ⟨prior, valid⟩ := model
  exact ⟨event.extend prior, (event.admit_conservative valid fresh accepted).valid⟩

end Silmaril.Milawa.Admission.SkolemEvent
