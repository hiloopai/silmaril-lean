module

public import Silmaril.Logic.Milawa.Admission.Extension.Defs

@[expose] public section

namespace Silmaril.Milawa.Admission.SkolemEvent

def freshSignature (event : SkolemEvent) (state : State) : Bool :=
  state.freshSignature event.name (.function event.formals event.runtimeBody)

def WitnessHolds (event : SkolemEvent) (interpret : Interpretation) (values : List Object)
    (witness : Object) : Prop :=
  event.body.eval interpret
    (bindValues (event.bound :: event.formals) (witness :: values)) ≠ .nil

open Classical in
/-- A choice in the proof model. If there is no witness, keep the old value. -/
noncomputable def chooseWitness (event : SkolemEvent) (prior : Interpretation)
    (values : List Object) : Object :=
  if h : ∃ witness, event.WitnessHolds prior values witness then Classical.choose h
  else prior event.name values

noncomputable def extend (event : SkolemEvent) (prior : Interpretation) : Interpretation :=
  assignSignature event.name event.formals.length (event.chooseWitness prior) prior

/-- The conservative extension retains the old theory and realizes the exact source clause. -/
structure Conservative (event : SkolemEvent) (state next : State) (prior : Interpretation) : Prop where
  arities : next.context.arities = (event.name, event.formals.length) :: state.context.arities
  axioms : next.context.axioms = insertFormula event.witnessAxiom state.context.axioms
  theorems : next.context.theorems = state.context.theorems
  preservesCall : ∀ target args, target ≠ event.name ∨ args.length ≠ event.formals.length →
    event.extend prior target args = prior target args
  preservesFormula : ∀ f ∈ state.context.axioms ++ state.context.theorems, ∀ env,
    f.holds (event.extend prior) env ↔ f.holds prior env
  realizes : event.Realizes (event.extend prior)
  witnessAxiom : event.witnessAxiom.Valid (event.extend prior)
  valid : next.ValidModel (event.extend prior)

end Silmaril.Milawa.Admission.SkolemEvent
