module

public import Silmaril.Languages.Starlark.Functions.Builtins.Extremum.Defs
public import Silmaril.Languages.Starlark.Lists.Comparison.Operational.Defs

public section

namespace Silmaril.Languages.Starlark.Functions.Builtins

open Lists
open Lists.Iteration (SequentialCursor SequentialSteps enterIterator restoreIterators)

/-- A tied or worse key retains the incumbent pair, not merely its key value. -/
inductive ChoosesExtremum (kind : ExtremumKind) (heap : Heap) (new : Candidate) :
    Option Candidate → Except Error Candidate → Prop where
  | first : ChoosesExtremum kind heap new none (.ok new)
  | better {best : Candidate} : Comparison.OrderedAt heap kind.order Comparison.defaultDepth new.2 best.2 (.ok true) →
      ChoosesExtremum kind heap new (some best) (.ok new)
  | keep {best : Candidate} : Comparison.OrderedAt heap kind.order Comparison.defaultDepth new.2 best.2 (.ok false) →
      ChoosesExtremum kind heap new (some best) (.ok best)
  | fault {best : Candidate} {error : Error} :
      Comparison.OrderedAt heap kind.order Comparison.defaultDepth new.2 best.2 (.error error) →
      ChoosesExtremum kind heap new (some best) (.error error)

/-- Reached calls are sequenced by the cursor. A key error skips comparison;
comparison faults skip the tail. Cutoff does not advance the next item. -/
inductive ScansExtremum (kind : ExtremumKind) (calls : Lists.Value → State → Outcome Lists.Value → Prop) :
    Nat → SequentialCursor → Option Candidate → State → List Lists.Value → Outcome Lists.Value → Prop where
  | spent {cursor : SequentialCursor} {best : Option Candidate} {state : State} : ¬ SequentialSteps cursor none →
      ScansExtremum kind calls 0 cursor best state [] (.error (.extremumWorkLimit kind extremumBudget) state)
  | exactEnd {cursor : SequentialCursor} {best : Option Candidate} {state : State} : SequentialSteps cursor none →
      ScansExtremum kind calls 0 cursor best state [] (finishExtremum kind best state)
  | exhausted {fuel : Nat} {cursor : SequentialCursor} {best : Option Candidate} {state : State} : SequentialSteps cursor none →
      ScansExtremum kind calls (fuel + 1) cursor best state [] (finishExtremum kind best state)
  | keyFault {fuel : Nat} {cursor rest : SequentialCursor} {best : Option Candidate} {item : Lists.Value}
      {state reached : State} {error : Error} :
      SequentialSteps cursor (some (item, rest)) → calls item state (.error error reached) →
      ScansExtremum kind calls (fuel + 1) cursor best state [item] (.error error reached)
  | compareFault {fuel : Nat} {cursor rest : SequentialCursor} {best : Option Candidate} {item key : Lists.Value}
      {state reached : State} {error : Error} :
      SequentialSteps cursor (some (item, rest)) → calls item state (.ok key reached) →
      ChoosesExtremum kind reached.heap (item, key) best (.error error) →
      ScansExtremum kind calls (fuel + 1) cursor best state [item] (.error error reached)
  | step {fuel : Nat} {cursor rest : SequentialCursor} {best : Option Candidate} {item key : Lists.Value}
      {state reached : State} {chosen : Candidate} {visits : List Lists.Value} {out : Outcome Lists.Value} :
      SequentialSteps cursor (some (item, rest)) → calls item state (.ok key reached) →
      ChoosesExtremum kind reached.heap (item, key) best (.ok chosen) → ScansExtremum kind calls fuel rest (some chosen) reached visits out →
      ScansExtremum kind calls (fuel + 1) cursor best state (item :: visits) out

inductive Extremizes (kind : ExtremumKind) (calls : Lists.Value → State → Outcome Lists.Value → Prop)
    (input : ExtremumInput) (state : State) : Outcome Lists.Value → Prop where
  | acquireFault {error : Error} {reached : State} : acquireExtremum kind input state = .error error reached →
      Extremizes kind calls input state (.error error reached)
  | scan {guard : Option Address} {cursor : SequentialCursor} {reached : State}
      {visits : List Lists.Value} {out : Outcome Lists.Value} :
      acquireExtremum kind input state = .ok (guard, cursor) reached →
      ScansExtremum kind calls extremumBudget cursor none (enterIterator reached guard) visits out →
      Extremizes kind calls input state (restoreIterators reached.iterators out)

abbrev IdentityKey (item : Lists.Value) (state : State) (out : Outcome Lists.Value) : Prop :=
  out = .ok item state

inductive ExtremumCalls (kind : ExtremumKind) (actual : Actual) (state : State) : Outcome Lists.Value → Prop where
  | invalid {error : Error} : unpackExtremum kind actual = .error error →
      ExtremumCalls kind actual state (.error error state)
  | noInterpreter {input : ExtremumInput} {key : Lists.Value} : unpackExtremum kind actual = .ok (input, some key) →
      ExtremumCalls kind actual state (.error (.extremumKeyUnsupported kind) state)
  | identity {input : ExtremumInput} {out : Outcome Lists.Value} : unpackExtremum kind actual = .ok (input, none) →
      Extremizes kind IdentityKey input state out → ExtremumCalls kind actual state out

end Silmaril.Languages.Starlark.Functions.Builtins
