module

public import Silmaril.Logic.Milawa.Admission.Extension.Defs
import Silmaril.Proofs.Logic.Milawa.Admission.Extension
import Silmaril.Proofs.Logic.Milawa.Admission

public section

namespace Silmaril.Milawa.Admission

/-- Every other signature, including other arities of the same name, retains its old value. -/
theorem DefineEvent.assign_preserves_call (event : DefineEvent) (run : List Object → Object)
    (prior : Interpretation) (target : String) (args : List Object)
    (outside : target ≠ event.name ∨ args.length ≠ event.formals.length) :
    event.assign run prior target args = prior target args :=
  Proofs.assign_agrees event run prior target args outside

/-- A name-free formula has the same truth value at each valuation after the update. -/
theorem DefineEvent.extend_preserves_formula (event : DefineEvent) (prior : Interpretation)
    (env : Valuation) (formula : Formula) (absent : formula.mentions event.name = false) :
    formula.holds (event.extend prior) env ↔ formula.holds prior env :=
  Proofs.holds_agrees (fun target different args => Proofs.assign_agrees event _ prior target args
    (.inl different)) env formula absent

/-- Every formula in the old signature has the same truth value. The freshness check also
scans the stored axiom and theorem tables, which can contain inactive names. -/
theorem DefineEvent.extend_preserves_prior_language (event : DefineEvent) (state : State)
    (prior : Interpretation) (env : Valuation) (formula : Formula)
    (unbound : state.context.arities.lookup event.name = none)
    (formed : formula.wellFormed (arity state.context) = true) :
    formula.holds (event.extend prior) env ↔ formula.holds prior env :=
  event.extend_preserves_formula prior env formula
    (Proofs.formula_absent (fun count => by simp [arity, unbound]) formula formed)

/-- The fresh nonrecursive profile constructs a model of the actual admitted context.
The exact source equation follows from the body evaluation and the admitted closure check. -/
theorem DefineEvent.admit_fresh_nonrecursive {event : DefineEvent} {state next : State}
    {prior : Interpretation} (model : state.ValidModel prior)
    (fresh : event.freshNonrecursive state = true) (accepted : event.admit state = .ok next) :
    next.context.arities = (event.name, event.formals.length) :: state.context.arities ∧
      event.Realizes (event.extend prior) ∧ event.equation.Valid (event.extend prior) ∧
      next.ValidModel (event.extend prior) :=
  let ⟨arities, realizes, valid⟩ := Proofs.fresh_sound model fresh accepted
  ⟨arities, realizes, Proofs.define_admit_equation_valid realizes accepted, valid⟩

/-- An admitted duplicate equation retains the original model. -/
theorem DefineEvent.admit_duplicate_model {event : DefineEvent} {state next : State}
    {interpret : Interpretation} (model : state.ValidModel interpret)
    (present : event.equation ∈ state.context.axioms)
    (accepted : event.admit state = .ok next) : next.ValidModel interpret :=
  ⟨Proofs.define_admit_duplicate model.1 present accepted, model.2⟩

/-- The modeled replay step uses the actual admission checker to form its next state. -/
theorem Event.admitNonrecursive_sound {event : Event} {state next : State}
    {prior updated : Interpretation} (model : state.ValidModel prior)
    (accepted : event.admitNonrecursive state prior = .ok (next, updated)) :
    next.ValidModel updated :=
  Proofs.step_sound model accepted

end Silmaril.Milawa.Admission
