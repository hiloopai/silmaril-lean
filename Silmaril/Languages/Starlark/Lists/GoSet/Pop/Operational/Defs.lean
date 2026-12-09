module

public import Silmaril.Languages.Starlark.Lists.GoSet.Pop.Defs
public import Silmaril.Languages.Starlark.Lists.GoSet.Runtime.Operational.Defs

public section

namespace Silmaril.Languages.Starlark.Lists.GoSet

inductive PlansPop (members : List Value) : Except Error (Option (List Value)) → Prop where
  | fault {error} : Snapshot.CodesMembers Runtime.inputLimit members (.error error) → PlansPop members (.error error)
  | dropHead {codes} : Snapshot.CodesMembers Runtime.inputLimit members (.ok codes) → PlansPop members (.ok (some members.tail))

/-- Selection precedes mutation. A nonempty result returns the observed head
only after successful deletion, preserving the edit's faults verbatim. -/
inductive Pops (state : State) (address : Address) : Outcome Value → Prop where
  | readFault {error} : Runtime.Observes state.heap address (.error error) → Pops state address (.error error state)
  | empty {frozen} : Runtime.Observes state.heap address (.ok ([], frozen)) → Pops state address (.error .setPopEmpty state)
  | nonempty {first rest frozen edited} : Runtime.Observes state.heap address (.ok (first :: rest, frozen)) →
      Runtime.EditsMembers state address PlansPop edited → Pops state address (edited.resume fun _ => pure first)

end Silmaril.Languages.Starlark.Lists.GoSet
