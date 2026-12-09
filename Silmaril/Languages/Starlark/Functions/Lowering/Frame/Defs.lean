module

public import Silmaril.Languages.Starlark.Functions.Lowering.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Functions.Lowering

open Lists (State Outcome)

def Scratch (start : Nat) (binding : Binding) : Prop :=
  ∃ index, start ≤ index ∧ binding = temporary index

/-- Scratch writes use the frame's direct bindings and allocate no heap cells. -/
def ScratchFree (state : State) : Prop :=
  ∀ index, state.slots (temporary index) = none

/-- Keep the heap, iterator stack, output traces, render option and lexical slot map. Ignore only the
direct bindings of compiler scratch names at or above the given offset. -/
structure StateMatch (start : Nat) (source target : State) : Prop where
  heap : source.heap = target.heap
  iterators : source.iterators = target.iterators
  slots : source.slots = target.slots
  reports : source.reports = target.reports
  printTrace : source.printTrace = target.printTrace
  callableRender : source.callableRender = target.callableRender
  frozenListIndexDiagnostic : source.frozenListIndexDiagnostic = target.frozenListIndexDiagnostic
  recursiveCallDiagnostic : source.recursiveCallDiagnostic = target.recursiveCallDiagnostic
  boundSearchIdentity : source.boundSearchIdentity = target.boundSearchIdentity
  setCardinality : source.setCardinality = target.setCardinality
  bindings : ∀ name, ¬ Scratch start name → source.bindings name = target.bindings name

/-- The same successful value or error, with the exact state after scratch projection. -/
inductive OutcomeMatch (start : Nat) {α : Type} : Outcome α → Outcome α → Prop where
  | ok {value : α} {s t : State} : StateMatch start s t → OutcomeMatch start (.ok value s) (.ok value t)
  | error {error : Lists.Error} {s t : State} :
      StateMatch start s t → OutcomeMatch start (.error error s) (.error error t)

end Silmaril.Languages.Starlark.Functions.Lowering
