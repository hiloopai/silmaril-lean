module

public import Silmaril.Logic.Milawa.Admission.Skolem.Defs
import Silmaril.Proofs.Logic.Milawa.Admission
import Silmaril.Proofs.Logic.Milawa.Admission.Extension

public section

namespace Silmaril.Milawa.Admission.Proofs

theorem skolem_conservative {event : SkolemEvent} {state next : State} {prior : Interpretation}
    (model : state.ValidModel prior) (fresh : event.freshSignature state = true)
    (accepted : event.admit state = .ok next) : event.Conservative state next prior := by
  classical
  have freshArity := fresh_arity_absent
    (name := event.name) (key := .function event.formals event.runtimeBody) fresh
  obtain ⟨arities, axioms, theorems, closed, formed⟩ := skolem_admit_shape freshArity accepted
  have absent := term_absent (name := event.name) (fun count => by simp [arity, freshArity]) event.body formed
  have calls (target : String) (args : List Object)
      (outside : target ≠ event.name ∨ args.length ≠ event.formals.length) :
      event.extend prior target args = prior target args :=
    assign_signature_agrees event.name event.formals.length (event.chooseWitness prior) prior target args outside
  have agree target different args := calls target args (.inl different)
  have body (values : List Object) (w : Object) :
      event.WitnessHolds (event.extend prior) values w ↔ event.WitnessHolds prior values w := by
    unfold SkolemEvent.WitnessHolds
    rw [eval_agrees agree _ event.body absent]
  have realized : event.Realizes (event.extend prior) := by
    intro values length has
    change ∃ w, event.WitnessHolds (event.extend prior) values w at has
    change event.WitnessHolds (event.extend prior) values (event.extend prior event.name values)
    obtain ⟨w, witness⟩ := has
    have existsPrior : ∃ w, event.WitnessHolds prior values w := ⟨w, (body _ _).mp witness⟩
    apply (body _ _).mpr
    simpa [SkolemEvent.extend, assignSignature, length, SkolemEvent.chooseWitness,
      dite_eq_left existsPrior] using Classical.choose_spec existsPrior
  have preserved := reassigned_signature_model event.formals.length (event.chooseWitness prior) model fresh
  exact ⟨arities, axioms, theorems, calls,
    fun f mem env => holds_agrees agree env f (fresh_formulas_absent fresh mem),
    realized, witnessAxiom_valid closed realized,
    skolem_admit_valid preserved.1 realized accepted, preserved.2⟩

end Silmaril.Milawa.Admission.Proofs
